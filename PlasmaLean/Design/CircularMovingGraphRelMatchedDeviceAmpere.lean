/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDeviceCurrent

/-! # Uniform area constants and the physical current on the selected device -/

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
namespace Mollifier
variable {τ β : ℝ} (v : Device τ β) {r M : ℝ}

variable {v}
namespace Traces
variable (u : Traces v)

theorem uniform : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ r ∈ Ioc (0:ℝ) ε, ∀ M ≥ C, Sheet (outsideRegion v) r M (sheets v) u.weight := by
  obtain ⟨δ,A,p,a,f⟩ := u.first.area_estimate
  obtain ⟨η,B,q,b,g⟩ := u.last.area_estimate
  obtain ⟨D,d,j⟩ := u.bounded
  refine ⟨min δ η,max D (A+B),lt_min p q,lt_max_of_lt_left d,?_⟩
  intro r h M e
  obtain ⟨i,l⟩ := max_le_iff.mp e
  refine ⟨d.trans_le i,finite_sheets v,u.measurable,u.contained,
    j.mono fun _ m => m.trans i,?_⟩
  intro x
  have y := f r ⟨h.1,h.2.trans (min_le_left _ _)⟩ x
  have z := g r ⟨h.1,h.2.trans (min_le_right _ _)⟩ x
  unfold sheets both Measure.real
  rw [add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  apply (add_le_add y z).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right l (sq_nonneg _)

def physical (v : Device τ β) (w L : ℝ) :=
  smoothField (w/L) (selfField v) ∘ Dilation.back L

theorem physical_curl {w L : ℝ} (p : 0 < w) (l : 0 < L) (x : Space) :
    fieldCurl (physical v w L) x =
      sheetCurrent w (surface L (sheets v)) (fun y => u.weight (L⁻¹ • y)) x := by
  have t := current_expand l (w/L) (sheets v) u.measurable x
  rw [mul_div_cancel₀ _ l.ne'] at t
  rw [physical,scaled_curl,u.curl (div_pos p l),t]
  rfl

end Traces

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
