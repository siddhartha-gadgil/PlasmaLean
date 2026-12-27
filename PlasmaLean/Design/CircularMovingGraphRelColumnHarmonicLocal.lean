/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnHarmonicEstimate

/-! # First harmonic estimate for smooth annular cutoffs of the singular energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

/-- Normal and annular cutoff on a scalar radial coefficient. -/
def localize (χ u : ℝ → ℝ) (y : Y) := beta y.1 * χ ‖y.2‖ * u ‖y.2‖

variable {α B R b : ℝ} {χ u : ℝ → ℝ} {f : Y → ℝ} {E : ℝ → Space}

theorem local_smooth (c : ContDiff ℝ ∞ χ) (l : 0 < b)
    (off : ∀ r, 0 ≤ r → r < b → χ r = 0)
    (d : ∀ r, 0 < r → ContDiffAt ℝ ∞ u r) :
    ContDiff ℝ ∞ (localize χ u) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : y.2 = 0
  · have t : ∀ᶠ x : Y in 𝓝 y, ‖x.2‖ < b :=
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by simpa [h] using l))
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (t.mono fun x hx => by simp [localize,off _ (norm_nonneg _) hx])
  have v : ContDiffAt ℝ ∞ (fun x : Y => ‖x.2‖) y := contDiffAt_snd.norm ℝ h
  exact ((beta_smooth.comp contDiff_fst).contDiffAt.mul
    (c.contDiffAt.comp _ v)).mul ((d _ (norm_pos_iff.mpr h)).comp y v)

/-- Slope coefficient in the term containing the electric component of
the drift. Derivatives of the cutoffs are accounted for separately. -/
def radialSlope (u : ℝ → ℝ) (r : ℝ) := deriv u r / r

theorem local_estimate (cf : ContDiff ℝ ∞ f) (s : HasCompactSupport f)
    (e : Measurable E) (h : ∀ᵐ z, ‖E z‖ ≤ B)
    (a : 0 < α) (p : 0 ≤ R) (pb : 0 < b)
    (c : ContDiff ℝ ∞ χ) (n : ∀ r, 0 ≤ χ r)
    (off : ∀ r, 0 ≤ r → r < b → χ r = 0) (cap : ∀ r, R < r → χ r = 0)
    (d : ∀ r, 0 < r → ContDiffAt ℝ ∞ u r)
    (pos : ∀ r, 0 < r → 0 ≤ u r)
    (j : ∀ r, 0 < r → |deriv u r/r| * r^2 ≤ 3*u r) :
    |∫ y : Y, localize χ (radialSlope u) y * ⟪y.2,E y.1⟫ * f y^2| ≤
      ((∫ y, dissipation α (localize χ u) f y) +
        27*B^2*R/α * (∫ y, localize χ u y * f y^2))/2 := by
  have m : ∀ r, 0 < r → ContDiffAt ℝ ∞ (radialSlope u) r := by
    intro r pr
    exact ((d r pr).derivWithin (by simp)).div
      contDiffAt_id pr.ne'
  refine estimate cf s (local_smooth c pb off m) ?_ e h a p pb
    (local_smooth c pb off d).continuous ?_ ?_ ?_ ?_
  · intro z p q eq
    simp [localize,eq]
  · intro y
    by_cases t : ‖y.2‖ < b
    · simp [localize,off _ (norm_nonneg _) t]
    exact mul_nonneg (mul_nonneg (beta_pos _).le (n _)) (pos _ (pb.trans_le (not_lt.mp t)))
  · intro y t
    simp [localize,off _ (norm_nonneg _) t]
  · intro y
    by_cases t : ‖y.2‖ < b
    · simp [localize,off _ (norm_nonneg _) t]
    have q := mul_nonneg (beta_pos y.1).le (n ‖y.2‖)
    rw [localize,localize,abs_mul,abs_of_nonneg q,radialSlope]
    linarith only [mul_le_mul_of_nonneg_left (j _ (pb.trans_le (not_lt.mp t))) q]
  intro y hy
  by_contra! t
  exact hy (by simp [localize,cap _ t])

theorem inverse_estimate (cf : ContDiff ℝ ∞ f) (s : HasCompactSupport f)
    (e : Measurable E) (h : ∀ᵐ z, ‖E z‖ ≤ B)
    (a : 0 < α) (p : 0 ≤ R) (pb : 0 < b)
    (c : ContDiff ℝ ∞ χ) (n : ∀ r, 0 ≤ χ r)
    (off : ∀ r, 0 ≤ r → r < b → χ r = 0) (cap : ∀ r, R < r → χ r = 0) (ε : ℝ) :
    |∫ y : Y, localize χ (radialSlope (singular ε)) y * ⟪y.2,E y.1⟫ * f y^2| ≤
      ((∫ y, dissipation α (localize χ (singular ε)) f y) +
        27*B^2*R/α * (∫ y, localize χ (singular ε) y * f y^2))/2 := by
  refine local_estimate cf s e h a p pb c n off cap ?_
    (fun r t => div_nonneg (Compensated.wp ε r) t.le) (fun _ t => singular_slope ε t)
  intro r t
  exact ((contDiffAt_const.add (contDiffAt_id.pow 2)).inv
    (show ε^2+r^2 ≠ 0 by positivity)).div contDiffAt_id t.ne'

/-- The corresponding entropy floor in the unweighted estimate. -/
theorem floor_estimate (cf : ContDiff ℝ ∞ f) (s : HasCompactSupport f)
    (e : Measurable E) (h : ∀ᵐ z, ‖E z‖ ≤ B)
    (a : 0 < α) (p : 0 ≤ R) (pb : 0 < b)
    (c : ContDiff ℝ ∞ χ) (n : ∀ r, 0 ≤ χ r)
    (off : ∀ r, 0 ≤ r → r < b → χ r = 0) (cap : ∀ r, R < r → χ r = 0) :
    |∫ y : Y, localize χ (radialSlope (fun r => r⁻¹)) y * ⟪y.2,E y.1⟫ * f y^2| ≤
      ((∫ y, dissipation α (localize χ (fun r => r⁻¹)) f y) +
        27*B^2*R/α * (∫ y, localize χ (fun r => r⁻¹) y * f y^2))/2 := by
  refine local_estimate cf s e h a p pb c n off cap
    (fun r t => contDiffAt_id.inv t.ne') (fun r t => (inv_pos.mpr t).le) ?_
  intro r t
  erw [((hasDerivAt_id' r).inv t.ne').deriv]
  rw [abs_div,abs_of_pos t,abs_div,abs_neg,abs_one,
    abs_of_nonneg (sq_nonneg _)]
  field_simp
  norm_num

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
