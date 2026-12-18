//! Opt-in, inventory-only project capture. The compatibility compiler does not
//! use this module. See docs/snapshot.md for the closed W05 schema.
mod snapshot;
mod view;

pub use snapshot::*;
pub use view::{FileView, ViewError};
