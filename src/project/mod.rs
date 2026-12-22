//! Opt-in project capture. The compatibility compiler does not use this module.
//! See docs/snapshot.md for the input schema and docs/project-emit.md for W06.
mod emit;
mod publication;
mod snapshot;
mod translate;
mod view;
mod worker;

pub use emit::*;
pub use publication::{StagedTranslation, TranslationArtifact, TranslationTarget};
pub use snapshot::*;
pub use translate::LinkedProject;
pub(crate) use view::valid_path;
pub use view::{FileView, ViewError};
