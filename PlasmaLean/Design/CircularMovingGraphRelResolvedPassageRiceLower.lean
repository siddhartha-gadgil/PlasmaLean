/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceInequality
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceSmooth
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceApprox

/-! # The reverse crossing inequality from the kinetic martingale -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

variable {u : Jet Phase} {σ : ℝ}

/-- No pathwise regularity of the velocity at contact is needed. Every smooth
phase test paying at most one unit per oriented passage can be paired with
the left endpoint of each time cell via the martingale identity. -/
theorem counted_lower (d : Cuts.Regular D) (a : Cuts.Regular A) (m : MeasurableSet A)
    (p : Process D y i P) {C : ℝ} (h : Approx D A y i σ C) :
    ENNReal.ofReal C ≤ ∫⁻ z, passages A σ z ∂P := by
  have b : Tendsto (fun x : ℝ => C-x) (𝓝[>] (0:ℝ)) (𝓝 C) := by
    simpa using (tendsto_const_nhds (x := C)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0)))
  apply le_of_tendsto (ENNReal.tendsto_ofReal b)
  filter_upwards [self_mem_nhdsWithin] with ε (e : 0 < ε)
  obtain ⟨u,t,j,χ,c,q,l,g⟩ := h ε e
  have v := (smooth_limit d a p t j c q l).const_mul (-σ)
  exact (ENNReal.ofReal_le_ofReal (ge_of_tendsto v g)).trans (mean_lower d a m p t j σ)

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
