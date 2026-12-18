//! CP-02, ProjectSnapshot 1.0. Struct field order is the wire key order.
use crate::project::{Payload, SnapshotError};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::fmt::Write;

const MAX_DOCUMENT: usize = 1 << 20;
pub(crate) const MAX_ITEMS: usize = 256;
const FAMILY: &str = "ProjectSnapshot";
type Result<T> = std::result::Result<T, SnapshotError>;

pub(crate) fn hash(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

pub(crate) fn digest(value: &str) -> bool {
    value.len() == 64 && lower_hex(value)
}

fn lower_hex(value: &str) -> bool {
    value
        .bytes()
        .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
}

// Wire values never pass through a host Unicode string or floating-point number.
// In particular, lone JS surrogates are preserved as individual u16s.
macro_rules! hex_sequence {
    ($name:ident, $unit:ty, $width:literal, $limit:literal, $fmt:literal) => {
        pub(crate) mod $name {
            use super::{Deserialize, Write, lower_hex};
            use serde::{Deserializer, Serializer, de::Error};

            pub fn serialize<S: Serializer>(units: &[$unit], s: S) -> Result<S::Ok, S::Error> {
                let mut hex = String::with_capacity(units.len() * $width);
                for unit in units {
                    write!(&mut hex, $fmt, unit).unwrap();
                }
                s.serialize_str(&hex)
            }

            pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<$unit>, D::Error> {
                let hex = <&str>::deserialize(d)?;
                if hex.len() > $limit * $width || hex.len() % $width != 0 || !lower_hex(hex) {
                    return Err(D::Error::custom("invalid hexadecimal sequence"));
                }
                Ok((0..hex.len())
                    .step_by($width)
                    .map(|i| <$unit>::from_str_radix(&hex[i..i + $width], 16).unwrap())
                    .collect())
            }
        }
    };
}

hex_sequence!(raw, u8, 2, 65536, "{:02x}");
hex_sequence!(output, u8, 2, 4194304, "{:02x}");
hex_sequence!(units, u16, 4, 4096, "{:04x}");

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Envelope {
    dependencies: Vec<String>,
    digest: String,
    family: String,
    length: String,
    major: String,
    minor: String,
    pub payload: Payload,
    producer: String,
    pub request: String,
}

impl Envelope {
    pub fn seal(payload: Payload, producer: &str) -> Result<Self> {
        if !digest(producer) {
            return Err(SnapshotError::Invalid("producer digest"));
        }
        payload.validate()?;
        let bytes = serde_json::to_vec(&payload).map_err(|_| SnapshotError::Invalid("payload"))?;
        let digest = hash(&bytes);
        let request = hash(format!("{FAMILY}/1.0\n{producer}\n{digest}").as_bytes());
        let tools = &payload.tools;
        let mut dependencies = vec![
            tools.adapter.clone(),
            tools.compiler.clone(),
            tools.host.clone(),
        ];
        dependencies.extend(tools.libraries.iter().map(|lib| lib.digest.clone()));
        let envelope = Self {
            dependencies,
            digest,
            family: FAMILY.into(),
            length: bytes.len().to_string(),
            major: "1".into(),
            minor: "0".into(),
            payload,
            producer: producer.into(),
            request,
        };
        if envelope.encode().len() > MAX_DOCUMENT {
            return Err(SnapshotError::Limit);
        }
        Ok(envelope)
    }

    pub fn encode(&self) -> Vec<u8> {
        // All keys are static and all values are strings, sequences or records.
        serde_json::to_vec(self).expect("serializable snapshot")
    }

    pub fn decode(bytes: &[u8]) -> Result<Self> {
        if bytes.len() > MAX_DOCUMENT {
            return Err(SnapshotError::Limit);
        }
        // No legal strings in this schema need escapes or contain JSON delimiters.
        // Reject excessive nesting and array lengths before allocating records.
        let mut stack = Vec::new();
        let mut quoted = false;
        for &b in bytes {
            if !(0x21..=0x7e).contains(&b) || b == b'\\' {
                return Err(SnapshotError::Invalid("noncanonical character"));
            }
            if b == b'"' {
                quoted = !quoted;
            }
            if quoted {
                continue;
            }
            match b {
                b'[' | b'{' => {
                    if stack.len() == 8 {
                        return Err(SnapshotError::Limit);
                    }
                    stack.push((b, 0usize));
                }
                b']' | b'}' => {
                    stack.pop();
                }
                b',' => {
                    if let Some((b'[', count)) = stack.last_mut() {
                        *count += 1;
                        if *count >= MAX_ITEMS {
                            return Err(SnapshotError::Limit);
                        }
                    }
                }
                _ => {}
            }
        }
        // Typed structs reject duplicates, unknown fields and unknown enum tags.
        let raw: Self =
            serde_json::from_slice(bytes).map_err(|_| SnapshotError::Invalid("schema"))?;
        if raw.family != FAMILY || raw.major != "1" || raw.minor != "0" {
            return Err(SnapshotError::Invalid("schema version"));
        }
        // Never allocate from the declared length. Reconstruct every derived
        // field, including the canonical decimal length and dependency order.
        let envelope = Self::seal(raw.payload, &raw.producer)?;
        if envelope.encode() != bytes {
            return Err(SnapshotError::Invalid(
                "noncanonical or inconsistent envelope",
            ));
        }
        Ok(envelope)
    }
}
