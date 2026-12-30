//! Convert a typed displacement and a frame-tagged covariance to `faer`,
//! apply a numerical product, then reconstruct the typed results.
//!
//! Run with `cargo run --example 20_faer_interop --features faer`.

use affn::cartesian::Displacement;
use affn::faer_interop::{
    symmetric_matrix3_from_mat, symmetric_matrix3_to_mat, vector_from_col, vector_to_col,
};
use affn::frames::ReferenceFrame;
use affn::matrix3::SymmetricFrameMatrix3;
use affn::qtty::unit::Meter;

#[derive(Debug, Copy, Clone)]
struct World;
impl ReferenceFrame for World {
    fn frame_name() -> &'static str {
        "World"
    }
}

fn main() {
    let displacement = Displacement::<World, Meter>::new(3.0, 4.0, 0.0);
    let column = vector_to_col(&displacement);

    let covariance = SymmetricFrameMatrix3::<World>::from_diagonal([1.0, 4.0, 9.0]);
    let matrix = symmetric_matrix3_to_mat(&covariance);

    // Numerical product in faer: P v, still untyped.
    let mapped = &matrix * &column;

    let recovered_vector = vector_from_col::<World, Meter, f64>(column.as_ref()).unwrap();
    let recovered_covariance = symmetric_matrix3_from_mat::<World>(matrix.as_ref()).unwrap();

    println!(
        "displacement = [{:.1}, {:.1}, {:.1}] m",
        recovered_vector.x().value(),
        recovered_vector.y().value(),
        recovered_vector.z().value()
    );
    println!(
        "covariance diagonal = {:?}",
        [
            recovered_covariance.diagonal()[0],
            recovered_covariance.diagonal()[1],
            recovered_covariance.diagonal()[2]
        ]
    );
    println!(
        "P v = [{:.1}, {:.1}, {:.1}]",
        mapped[0], mapped[1], mapped[2]
    );
}
