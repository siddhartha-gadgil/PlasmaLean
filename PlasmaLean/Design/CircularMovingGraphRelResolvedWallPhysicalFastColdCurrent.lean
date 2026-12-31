/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdFaces

/-! # A uniform, pressure-relative bound on the matched sheet current -/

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

open Forms
variable {g : ℝ → ℝ} {A B : ℝ}

theorem pressure_min (J : Gaps u) (p : 0 < r) (z : Space) :
    28.8 * fraction r (outsideRegion v) z ≤ J.pressure r z := by
  obtain ⟨K,_,a⟩ := J.first.uniform
  obtain ⟨D,_,b⟩ := J.last.uniform
  have i := (trial_bound (a:=32) (b:=28.8) v.v.dom.nested
    (a _ (le_max_left K D)) (b _ (le_max_right K D)) p z).1
  rwa [min_eq_right (by norm_num : (28.8:ℝ) ≤ 32)] at i

theorem jump_bound (p : 0 < r) (z : Space)
    (e : ∀ᵐ y ∂sheets v, ‖u.weight y‖ ≤ B) :
    ‖sheetCurrent r (sheets v) u.weight z‖ ≤ B * mass r (sheets v) z := by
  obtain ⟨M,a⟩ := (Mollifier.smooth r).continuous.bounded_above_of_compact_support
    (Mollifier.compact p)
  have i := u.integrable.bdd_smul M
    (show AEStronglyMeasurable (fun y : Space => Mollifier.density r (z-y)) (sheets v) from
      ((Mollifier.smooth r).continuous.comp (continuous_const.sub continuous_id)
        ).aestronglyMeasurable)
    (Eventually.of_forall fun _ => a _)
  rw [sheetCurrent,mass,Mollifier.average,← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae i.norm
    ((kernel_int v p z).const_mul B) ?_)
  filter_upwards [e] with y hy
  change ‖Mollifier.density r (z-y) • u.weight y‖ ≤ B * Mollifier.density r (z-y)
  rw [norm_smul,Real.norm_of_nonneg (Mollifier.nonneg p _),mul_comm]
  exact mul_le_mul_of_nonneg_right hy (Mollifier.nonneg p _)

/-- Apart from how small the relative radius must be, the only datum
from the magnetic geometry is an upper bound on the jump itself. -/
theorem Scale.current_bound (h : Scale g C) (J : Gaps u)
    (p : 0 ≤ B) (e : ∀ᵐ y ∂sheets v, ‖u.weight y‖ ≤ B) (a : C < A) :
    ∃ δ > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) δ, ∀ z : Space,
      g (fraction r (outsideRegion v) z) * (r * ‖sheetCurrent r (sheets v) u.weight z‖) ≤
        (A * B / 28.8) * J.pressure r z := by
  obtain ⟨δ,f,d⟩ := h.sheets_bound u a
  refine ⟨δ,f,?_⟩
  intro r i z
  have k := (h.bounds (Mollifier.range i.1 (outsideRegion v) z)).1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (jump_bound i.1 z e)
    i.1.le) k.le).trans ?_
  have j := mul_le_mul_of_nonneg_left (d r i z) p
  have m := mul_le_mul_of_nonneg_left (pressure_min J i.1 z)
    (mul_nonneg (h.pos.trans a).le p)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
  linarith only [j,m]

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
