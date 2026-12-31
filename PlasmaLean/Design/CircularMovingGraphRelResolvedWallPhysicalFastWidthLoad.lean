/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthCapacity

/-! # Applying warm capacity to a loaded matched device -/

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

theorem pressure_nonneg (J : Gaps u) (p : 0 < r) (z : Space) :
    0 ≤ J.pressure r z := by
  obtain ⟨K,_,a⟩ := J.first.uniform
  obtain ⟨D,_,b⟩ := J.last.uniform
  have g := trial_bound (a:=32) (b:=28.8) v.v.dom.nested
    (a _ (le_max_left K D)) (b _ (le_max_right K D)) p z
  exact (mul_nonneg (by norm_num) (Mollifier.range p (outsideRegion v) z).1).trans g.1

/-- A pointwise obstruction on the smoothed magnetic sheet. The phase cap
selected for the kinetic existence theorem is absent from this inequality. -/
theorem demand {b : Family J x q M 10} (d : Loaded b W D w Λ)
    (pm : 0 ≤ M) (p : 0 < q) (z : Space)
    (t : 1/2 < fraction (w/Λ) (outsideRegion v) z) :
    127 * ((w/Λ) * ‖sheetCurrent (w/Λ) (sheets v) u.weight z‖) ≤
      w*q * ((1 + M*(w/Λ)) * J.pressure (w/Λ) z) := by
  have a := (d.profile.data.prepared (Λ • z)).physical
  let S := D (w/Λ)
  have h : (J.state w Λ S).scale (Λ • z) = 1 := by
    have j := fraction_expand d.length (w/Λ) v.v.dom.oo.measurableSet (Λ • z)
    rw [mul_div_cancel₀ _ d.length.ne',inv_smul_smul₀ d.length.ne'] at j
    exact cold_high (t.le.trans_eq j.symm)
  have i : (J.state w Λ S).current (Λ • z) =
      Λ⁻¹ • sheetCurrent (w/Λ) (sheets v) u.weight z := by
    have j := current_expand d.length (w/Λ) (sheets v) u.measurable (Λ • z)
    rw [mul_div_cancel₀ _ d.length.ne',inv_smul_smul₀ d.length.ne'] at j
    exact j
  have l : (J.state w Λ S).stress (Λ • z) = S z :=
    congrArg S (inv_smul_smul₀ d.length.ne' z)
  rw [h,i,l,LaunchStress.pressure_identification J S d.length,
    inv_smul_smul₀ d.length.ne'] at a
  have pr := div_pos d.width d.length
  have k := capacity a p (pressure_nonneg J pr _) (mul_nonneg pm pr.le) (d.stress.bound z)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr d.length).le] at k
  simp only [div_eq_mul_inv] at k ⊢
  linarith only [mul_le_mul_of_nonneg_left k d.width.le]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
