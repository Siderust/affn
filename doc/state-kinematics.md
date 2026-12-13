# Free vectors and coordinate derivatives

An affine position carries its reference center and frame. A velocity vector
carries its frame and physical unit. Callers supply the reference motion and
time coordinate when transforming derivatives.

`Rotation3` rotates free vectors within a basis. `BasisChange` maps their
components between typed bases. Its matrix columns are the source basis axes
expressed in the destination basis. Both bases have the same handedness.
A rigid reference map applies the basis change and then adds an offset
expressed in the destination basis. The offset affects affine points only.

The formulas below use the convention that `R(t)` maps components expressed
in source frame A to components expressed in destination frame B. A dot is a
derivative with respect to the same physical time coordinate in both frames,
and every displacement/velocity is expressed in the frame named by its
subscript. For the same origin, with externally supplied R(t),

    r_B = R r_A
    v_B = R v_A + Rdot r_A

Rdot has inverse-time units. Its output must be converted into the velocity unit
before addition. For a moving destination origin, let `d_A(t)` be the
displacement from the source origin to the destination origin, expressed in A.
Let `d_dot_A` be its time derivative, also expressed in A. Then

    r_B = R (r_A - d_A)

    v_B = R (v_A - d_dot_A) + Rdot (r_A - d_A)

Thus `d_A` has length units, `d_dot_A` and `v_A` have length/time units, and
`Rdot` has inverse-time units. Both terms in the velocity equation therefore
have length/time units. A simple vector rotation is sufficient for a free
velocity vector, but not for the derivative of coordinates in a moving or
rotating frame. Earth orientation, UT1/EOP and TEME conventions belong to
Siderust.

The derivative under inverse and composition obeys

    Q = R^-1, Qdot = -Q Rdot Q
    T = S R, Tdot = Sdot R + S Rdot

`BlockDiagRotation6` represents `diag(R, R)`. For the covariance `P` of a
rotating-frame coordinate state, use `J P Jᵀ` with
`J = [[R, 0], [Rdot, R]]`. Evaluating the map at a fixed epoch does not make
`Rdot` vanish. `FrameMatrix6` can represent the full Jacobian.
