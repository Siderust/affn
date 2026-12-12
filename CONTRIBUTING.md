# Contributing to affn

Use English [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) for commits and PR titles. Fill in the organization PR template with the motivation, validation evidence, and any breaking changes or migration steps.

Initialize the pinned DevOps submodule with `git submodule update --init --recursive`. Follow the [shared release guide](https://github.com/Siderust/DevOps/blob/160b72eb96fab4abb2ef6f02832a91d0f42786c1/README.md#local-development-and-releases) to install Commitizen, rehearse a release, and recover a partial publication. Use Rust and Cargo 1.99.0 for release preparation.

Commitizen stores the release version in `.cz.toml` and updates the root crate version in `Cargo.toml`. Its pre-bump hook applies the new version to `affn-derive` and the internal dependency requirement, then delegates lockfile synchronization to DevOps. Cargo uses the root workspace lockfile even when invoked with the derive manifest. Both crates share a version starting with the first release prepared with this workflow.

The publication workflow accepts tags on `main` and publishes `affn-derive` and `affn` in Cargo dependency order. Configure the protected `crates-io` environment with reviewers, release tag access, and access from `main` for recovery. Store the scoped `CRATES_IO_TOKEN` in that environment. To recover a partial publication, dispatch from `main` with the original tag, the release commit SHA, and the still-missing package names.

Integrate with a merge commit whose subject matches the Conventional Commit PR title. For release PRs, preserve the original Commitizen commit so its tag resolves to a commit on `main`.
