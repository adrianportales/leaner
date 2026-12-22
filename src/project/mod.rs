//! Opt-in project capture. The compatibility compiler does not use this module.
//! See docs/snapshot.md for the input schema and docs/project-emit.md for W06.
mod emit;
mod helper;
mod manifest;
mod parser;
mod plan;
mod proof;
mod publication;
mod snapshot;
mod translate;
mod view;
mod worker;

pub use emit::*;
pub use helper::HelperPackage;
pub use parser::verify_parser_installation;
pub use plan::{LoadKind, LoadPlan, LoadRequest};
pub use proof::CertificateCandidate;
pub use publication::{StagedTranslation, TranslationArtifact, TranslationTarget};
pub use snapshot::*;
pub use translate::LinkedProject;
pub(crate) use view::valid_path;
pub use view::{FileView, ViewError};
