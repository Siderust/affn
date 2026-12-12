# Contributing to affn

Use English [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) for commits and PR titles. Fill in the organization PR template with the motivation, validation evidence, and any breaking changes or migration steps.

Initialize the pinned DevOps submodule with `git submodule update --init --recursive`. Follow the [shared release guide](https://github.com/Siderust/DevOps/blob/3d3c9a5e251c249ac904b22f22ccb4e50ad92012/README.md#local-development-and-releases) to install Commitizen, rehearse a release, and recover a partial publication. Use Rust and Cargo 1.99.0 for release preparation.

Commitizen stores the release version in `.cz.toml` and updates the root crate version in `Cargo.toml`. Its version-file configuration updates `affn-derive` and the internal dependency requirement, and the shared DevOps hook synchronizes the lockfile. Cargo uses the root workspace lockfile even when invoked with the derive manifest. Both crates share a version starting with the first release prepared with this workflow.

The publication workflow accepts tags on `main` and publishes `affn-derive` and `affn` in Cargo dependency order. Configure the protected `crates-io` environment with reviewers, release tag access, and access from `main` for recovery. The publish workflow uses the organization secret `CARGO_REGISTRY_TOKEN`. To recover a partial publication, dispatch from `main` with the original tag, the release commit SHA, and the still-missing package names.

Integrate with a merge commit using the Conventional Commit PR title as its subject. GitHub pre-fills this subject, and the push audit validates it along with the other commits introduced to `main`. For release PRs, preserve the original Commitizen commit so its tag resolves to a commit on `main`.
