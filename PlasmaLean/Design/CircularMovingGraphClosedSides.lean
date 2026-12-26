/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAnnularGeometry

/-! # The closed shell and exterior as closures of their interiors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData
open CurvedFace
open scoped RealInnerProductSpace

variable (i o : CurvedFace)

/-- The outward normal ray approaches every face point through the open exterior. -/
theorem exterior_closed (oi : i.Outward (core i.R i.z)) :
    closure (interior (core i.R i.z)ᶜ) = (core i.R i.z)ᶜ := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn (circle 0)
  apply Subset.antisymm (closure_minimal interior_subset op.isClosed_compl)
  rw [interior_compl]
  intro x hx
  by_cases h : x ∈ closure (core i.R i.z)
  · rw [i.closure_core_eq oi] at h
    obtain ⟨q,rfl⟩ := h.resolve_left hx
    obtain ⟨a,pa,ray⟩ := oi
    have cont : Continuous (fun r : ℝ => i.tube (r,q)) :=
      (i.tube_analytic i.normal_analytic).continuous.comp (continuous_id.prodMk continuous_const)
    have lim : Tendsto (fun r : ℝ => i.tube (r,q)) (𝓝[>] 0) (𝓝 (i.toTestFace.map q)) := by
      simpa [CurvedFace.tube,CurvedFace.ray] using (cont.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    apply mem_closure_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds pa).filter_mono nhdsWithin_le_nhds]
      with r hr ra
    exact (ray r ⟨hr,ra⟩ q).2
  exact subset_closure h

/-- The shell includes both faces after taking the closure of its interior. -/
theorem shell_closed (oi : i.Outward (core i.R i.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) :
    closure (interior (core o.R o.z \ core i.R i.z)) = closure (core o.R o.z) \ core i.R i.z := by
  have op : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn (circle 0)
  rw [sdiff_eq,interior_inter,op.interior_eq,interior_compl]
  exact i.closure_annulus o oi nest

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
