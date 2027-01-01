# 19 · Embedded geometry and transforms

This package tests the public `affn` API as an isolated consumer of the
checkout. Its lockfile and Rust 1.99.0 toolchain pin make the qualification
reproducible. The toolchain pin applies to this example.

## Feature and target matrix

Set `default-features = false` on `affn` in your firmware manifest. Cargo
unifies features across target dependencies, so check other paths to `affn`
and `qtty` as well. The example uses its own Cargo workspace and has no
development dependencies.

| `affn` features | Minimum profile and APIs | Host Linux | Cortex-M4 | RISC-V RV32IMAC |
| --- | --- | --- | --- | --- |
| None | Core. Typed coordinates, frame and center transforms, rotation representations and SLERP, spherical reference surfaces | Run | Link + QEMU | Link + QEMU |
| `astro,scalar-rational` | Core. Adds astronomical frame markers and exact rational affine arithmetic | Run | Link + QEMU | Link + QEMU |
| `alloc` | Allocator required. Adds cubic Hermite tables and spherical geodesic rings, polygons, and multipolygons | Run | Link + QEMU | Link + QEMU |
| `serde,astro,scalar-rational` | Allocator required. Adds typed serialization. `serde` enables `alloc` | Run | Link + QEMU | Link + QEMU |
| Default `std`, with or without the other features | Standard library, including the `alloc` APIs | Run | Unsupported | Unsupported |

Cortex-M4 uses `thumbv7em-none-eabihf` on QEMU `mps2-an386`. RV32IMAC uses
`riscv32imac-unknown-none-elf` on single-hart QEMU `virt`, with soft floating
point and no boot firmware. The example is qualified on these emulators.
Physical hardware, ESP32, and other toolchains or targets remain unverified.

Core-only firmware has no global allocator. Hermite tables and geodesic
regions require `alloc`, including for callers with fixed-size input arrays.
Rotation SLERP is a separate fixed-size operation and remains available in
core. Geodesic regions use a sphere. Ellipsoidal geodesic regions remain
unavailable. The optional `faer` feature is a host or `alloc` conversion
boundary and is outside this firmware matrix. Ellipsoidal coordinate
conversions are part of core.

The workload uses the same typed API across profiles. Affn delegates real
scalar math to qtty, which uses standard-library math on the default host
profile and `libm` without `std`. Frame and center markers, model radii, and
any interpolation samples are supplied directly. The semihosting calls
report results to QEMU. The geometry routines require no OS services.

## Reproduce the checks

Run these commands from the repository root. The script runs the native
consumer, or inspects the target dependency graph, links firmware and runs it
under the selected emulator. On Ubuntu 24.04, install the `qemu-system-arm`
and `qemu-system-misc` packages for the two emulator commands.

```sh
rustup toolchain install 1.99.0 --profile minimal
rustup target add --toolchain 1.99.0 thumbv7em-none-eabihf riscv32imac-unknown-none-elf
examples/19_embedded_geometry/check.sh host
examples/19_embedded_geometry/check.sh thumbv7em-none-eabihf
examples/19_embedded_geometry/check.sh riscv32imac-unknown-none-elf
```

For link evidence alone, build the selected firmware from this directory.
Use no feature flags for the core workload beyond `--no-default-features`.
Add `--features alloc` to link with the example's 16 KiB allocator and run
the Hermite and region checks.

```sh
cd examples/19_embedded_geometry
cargo build --locked --release --no-default-features --target thumbv7em-none-eabihf
cargo build --locked --release --no-default-features --target riscv32imac-unknown-none-elf --features alloc
```

The runtime must print `affn geometry smoke passed` and exit successfully.
Expected values come from a quarter-turn plus translation, a 45° SLERP
midpoint, a quarter great circle, a quadratic trajectory sampled at its
midpoint, and an octant of the unit sphere. The small `f32` transform
uses a 2 × 10⁻⁶ m absolute tolerance to allow for rounding in the forward
and inverse trigonometric conversions. The small, well-conditioned `f64`
cases use 10⁻¹² in the asserted units, which allows accumulated rounding
error at the scales used here. Every profile is checked against the same
references. Broader numerical coverage lives in the repository's regression
suite.

A Cargo build attests to compilation and ELF linking. Running the image in
QEMU additionally exercises the math and feature gates at runtime. Physical
timing, peak RAM and stack use require separate measurements.
