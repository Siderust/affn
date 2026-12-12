#!/usr/bin/env bash
# Align the derive crate with the version already chosen by Commitizen.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

current=${CZ_PRE_CURRENT_VERSION:?Run this hook through Commitizen}
next=${CZ_PRE_NEW_VERSION:?Run this hook through Commitizen}
semver='^[0-9]+\.[0-9]+\.[0-9]+$'
[[ "$current" =~ $semver && "$next" =~ $semver ]]
derive_version=$(sed -nE 's/^version = "([^"]+)"$/\1/p' affn-derive/Cargo.toml)
requirement=$(sed -nE 's/^affn-derive = \{ version = "([^"]+)", path = "affn-derive" \}$/\1/p' Cargo.toml)
if [[ "$derive_version" != "$current" || "$requirement" != "$current" ]] &&
    [[ "$current" != 0.12.1 || "$derive_version" != 0.12.0 || "$requirement" != 0.12 ]]; then
    echo "The existing affn-derive version or dependency declaration is unexpected." >&2
    exit 1
fi

sed -i -E 's/^version = "[^"]+"$/version = "'"$next"'"/' affn-derive/Cargo.toml
sed -i -E 's/^(affn-derive = \{ version = ")[^"]+(", path = "affn-derive" \})$/\1'"$next"'\2/' Cargo.toml
git add -- affn-derive/Cargo.toml
bash .github/devops/scripts/sync-cargo-lockfiles.sh

# This first synchronized release leaves the normal bumps entirely to Commitizen.
sed -i 's|^version_files = .*|version_files = ["Cargo.toml:^version = ", "Cargo.toml:^affn-derive = ", "affn-derive/Cargo.toml:^version = "]|;
    s|^pre_bump_hooks = .*|pre_bump_hooks = ["bash .github/devops/scripts/sync-cargo-lockfiles.sh"]|' .cz.toml
git add -- .cz.toml
git rm -- scripts/sync-release-versions.sh
