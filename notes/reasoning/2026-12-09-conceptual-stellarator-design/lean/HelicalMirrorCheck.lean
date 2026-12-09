import Mathlib

/-! Scalar identities for the two-harmonic mirror candidate.
The return-map expansion, regularity estimates, and KAM argument are in helical-review.md. -/

namespace HelicalMirrorCheck

/-- The planar Hessian eigenvalue of |B| from its axis jet. -/
noncomputable def transverseHessian (e : ℝ) := e^2 / (4 * (1-e^2/4)) - e^2/8

theorem well_jet (e : ℝ) (he : 0 < e) (hsmall : e < 2) :
    0 < transverseHessian e ∧ 0 < e^2 / 4 := by
  have hden : 0 < 4 * (1-e^2/4) := by nlinarith [mul_pos (sub_pos.mpr hsmall) (by linarith : 0 < 2+e)]
  constructor
  · unfold transverseHessian
    apply sub_pos.mpr
    apply (lt_div_iff₀ hden).2
    nlinarith [sq_pos_of_pos he, sq_nonneg (e^2)]
  · positivity

theorem sample_jet : transverseHessian (1/2) = 17/480 ∧ ((1/2 : ℝ)^2/4) = 1/16 := by
  norm_num [transverseHessian]

/-- After u(r) = r² v(r²), the apparent polar singularities in the angular coefficient cancel. -/
theorem remove_polar_denominators (r v d n : ℝ) (hr : r ≠ 0) (hn : n ≠ 0) :
    n * (r^2*v)^2/r^2 +
      ((2*r*v + 2*r^3*d)^2/r^2 -
      2*(r^2*v)*(2*r*v + 2*r^3*d)/r^3 + 4*(r^2*v)^2/r^4)/n =
    n*r^2*v^2 + (4*v^2 + 4*r^2*v*d + 4*r^4*d^2)/n := by
  field_simp
  ring

/-- The linear-in-r² coefficient after using the Bessel equation for the fourth-order jet. -/
theorem single_mode_twist (c n : ℝ) (hn : n ≠ 0) :
    n*c^2 + 12*c*(c*n^2/12)/n = 2*n*c^2 := by
  field_simp
  ring

/-- The constant and quadratic-in-radius angular averages of the two specified harmonics. -/
theorem double_mode_rotation_twist :
    4*(1/2 : ℝ)^2/1 + 4*(1/4 : ℝ)^2/2 = 9/8 ∧
    2*1*(1/2 : ℝ)^2 + 2*2*(1/4 : ℝ)^2 = 3/4 := by
  norm_num

end HelicalMirrorCheck
