/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdModulus

/-! # An explicit fourth moment of the stress modulator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

/-- Apply Jensen to s=‖p‖²/H using the tangent at 3×14.99. Since
H≥m, this yields a lower bound for ∫‖p‖⁴/H from the pressure alone. -/
theorem ion_fourth (a : Matched.Seed) (l : ℝ)
    (h : 14.99 ≤ Layer.R a.law a.mass l) :
    (6/5)*14.99^2 * a.mass ≤ Layer.R₂ a.law a.mass l := by
  let _ := a.prob
  have p := a.mass_pos
  let H (x : Space) := Collision.H a.mass (l • x)
  have m (x : Space) : a.mass ≤ H x :=
    (Real.sqrt_sq p.le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have n (x : Space) : 0 < H x := p.trans_le (m x)
  let y (x : Space) := ‖x‖^2 / H x
  have j : Integrable y a.law := by
    apply a.radial.integrable
    exact Continuous.div₀ (by fun_prop) (by unfold H Collision.H; fun_prop) (fun u => (n u).ne')
  have g : Integrable (fun x => ‖x‖^4 / H x) a.law := by
    apply a.radial.integrable
    exact Continuous.div₀ (by fun_prop) (by unfold H Collision.H; fun_prop) (fun u => (n u).ne')
  have b (x : Space) :
      a.mass * (2*44.97 * y x - 44.97^2) ≤ ‖x‖^4 / H x := by
    calc
      _ ≤ a.mass * (y x)^2 := mul_le_mul_of_nonneg_left
        (by linarith only [sq_nonneg (y x - 44.97)]) p.le
      _ ≤ H x * (y x)^2 := mul_le_mul_of_nonneg_right (m x) (sq_nonneg _)
      _ = _ := by
        have q := n x
        unfold y
        field_simp
  have d := integral_mono (((j.const_mul (2*44.97)).sub
    (integrable_const (44.97^2))).const_mul a.mass) g b
  simp only [Pi.sub_apply] at d
  rw [integral_const_mul,integral_sub (j.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at d
  rw [R_eq] at h
  rw [R₂_eq]
  unfold y H at d
  linarith only [d,mul_le_mul_of_nonneg_left h p.le]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
