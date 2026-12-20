#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"

target=${1:-host}
case "$target" in
    host) runner=() ;;
    thumbv7em-none-eabihf) runner=(qemu-system-arm -machine mps2-an386) ;;
    riscv32imac-unknown-none-elf) runner=(qemu-system-riscv32 -machine virt -bios none -smp 1) ;;
    *) printf 'Unsupported target: %s\n' "$target" >&2; exit 2 ;;
esac

rustc -Vv
if [[ "$target" != host ]]; then
    "${runner[0]}" --version
fi

for profile in core core-extras alloc alloc-extras; do
    features=(--no-default-features)
    forbidden=std
    case "$profile" in
        core) forbidden='std|alloc' ;;
        core-extras) features+=(--features astro,scalar-rational); forbidden='std|alloc' ;;
        alloc) features+=(--features alloc) ;;
        alloc-extras) features+=(--features serde,astro,scalar-rational) ;;
    esac

    printf '\nChecking %s on %s\n' "$profile" "$target"
    if [[ "$target" == host ]]; then
        cargo run --locked --release "${features[@]}"
        continue
    fi

    # Host proc macros and build dependencies can use std. Test the target-side
    # normal graph with this consumer's features, separately from the ELF link.
    cargo tree --locked --target "$target" "${features[@]}" \
        --edges normal,no-proc-macro --prefix none --format $'{p}\t{f}' |
        awk -F '\t' -v forbidden="$forbidden" '
            $2 ~ "(^|,)(" forbidden ")(,|$)" {
                print "Unexpected target feature: " $0 > "/dev/stderr"
                failed = 1
            }
            { print }
            END { exit failed }
        '

    cargo build --locked --release --target "$target" "${features[@]}"
    firmware="${CARGO_TARGET_DIR:-target}/$target/release/affn-embedded-smoke"
    # Both the exit status and marker are checked. The timeout also catches
    # faults whose default handlers loop without reaching the panic handler.
    output=$(timeout 30s "${runner[@]}" -nographic \
        -semihosting-config enable=on,target=native -kernel "$firmware" 2>&1) || {
        printf '%s\n' "$output" >&2
        exit 1
    }
    printf '%s\n' "$output"
    grep -Fxq 'affn geometry smoke passed' <<< "$output"
done

if [[ "$target" == host ]]; then
    printf '\nChecking default std and std with all features on host\n'
    cargo run --locked --release
    cargo run --locked --release --all-features
fi
