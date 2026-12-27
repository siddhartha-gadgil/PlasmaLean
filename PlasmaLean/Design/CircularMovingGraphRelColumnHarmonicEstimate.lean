/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicIntegral

/-! # Absorption into half of the angular dissipation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

variable {α B R b : ℝ} {A W f : Y → ℝ} {E : ℝ → Space}

/-- Fixed-time first-harmonic estimate in (5). The radial factor A includes
the entire coefficient of p dot E, so it is the radial weight slope divided
by r, multiplied by the cutoffs. The field need only be measurable. -/
theorem estimate (c : ContDiff ℝ ∞ f) (s : HasCompactSupport f)
    (m : ContDiff ℝ ∞ A) (rad : ∀ z p q, ‖p‖ = ‖q‖ → A (z,p) = A (z,q))
    (e : Measurable E) (h : ∀ᵐ z, ‖E z‖ ≤ B)
    (a : 0 < α) (p : 0 ≤ R) (pb : 0 < b)
    (cw : Continuous W) (w : ∀ y, 0 ≤ W y)
    (off : ∀ y, ‖y.2‖ < b → W y = 0)
    (slope : ∀ y, |A y| * ‖y.2‖^2 ≤ 3*W y)
    (cap : ∀ y, A y ≠ 0 → ‖y.2‖ ≤ R) :
    |∫ y : Y, A y * ⟪y.2,E y.1⟫ * f y^2| ≤
      ((∫ y, dissipation α W f y) + 27*B^2*R/α * (∫ y, W y * f y^2))/2 := by
  have r := integrable_energy α cw pb off c s
  have k : HasCompactSupport (fun y => f y^2) := by simp_rw [sq]; exact s.mul_right
  have z : Integrable (fun y => W y * f y^2) := (cw.mul (c.continuous.pow 2)).integrable_of_hasCompactSupport k.mul_left
  have l := (r.add (z.const_mul (27*B^2*R/α))).div_const 2
  have q : ∀ᵐ y, |flux A f E y| ≤
      (dissipation α W f y + 27*B^2*R/α * (W y * f y^2))/2 := by
    have j : ∀ᵐ y : Y, ‖E y.1‖ ≤ B := Measure.quasiMeasurePreserving_fst.ae h
    filter_upwards [j] with y hy
    exact point a p y hy (w y) (slope y) (cap y)
  have u : Integrable (flux A f E) :=
    l.mono' (flux_meas m.continuous c e).aestronglyMeasurable
      (q.mono (fun _ t => by rwa [Real.norm_eq_abs]))
  rw [spatial_identity c s m rad e h u]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_ae u.abs l q).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_div,integral_add r (z.const_mul _),integral_const_mul]

/-- The inverse-square regularization divided by the radius. -/
def singular (ε r : ℝ) := w ε r / r

theorem singular_deriv (ε : ℝ) {r : ℝ} (p : 0 < r) :
    HasDerivAt (singular ε) (-2*(w ε r)^2 - w ε r/r^2) r := by
  have d : HasDerivAt (w ε) (-2*r*(w ε r)^2) r := by
    have j := (((hasDerivAt_id' r).pow 2).const_add (ε^2)).inv (by simp; positivity)
    convert j using 1
    · rfl
    unfold w Compensated.w
    simp only [Pi.pow_apply,div_eq_mul_inv,← inv_pow]
    push_cast
    ring
  convert d.div (hasDerivAt_id' r) p.ne' using 1
  · rfl
  field_simp

theorem singular_slope (ε : ℝ) {r : ℝ} (p : 0 < r) :
    |deriv (singular ε) r/r| * r^2 ≤ 3*singular ε r := by
  have c : 0 ≤ w ε r := Compensated.wp _ _
  have h : w ε r * r^2 ≤ 1 := Compensated.wr _ p
  rw [(singular_deriv ε p).deriv,abs_div,abs_of_pos p,
    abs_of_nonpos (show -2*(w ε r)^2 - w ε r/r^2 ≤ 0 by
      linarith [sq_nonneg (w ε r),div_nonneg c (sq_nonneg r)]),singular]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h c]

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
