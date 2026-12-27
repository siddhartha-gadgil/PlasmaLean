/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitExhaust
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumThroughout

/-! # Zero extension beyond a varying pulse interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)

variable {A B L : ℝ} {i : Fin 6} {f : ℝ → Total} {F : Spacetime → Space → ℝ}

/-- Time extension of a representative by zero outside the actual pulse.
The boundary times are discarded only in a.e. statements. -/
def during (A : ℝ) (F : Spacetime → Space → ℝ) (x : Spacetime) (p : Space) :=
  (Mild.Pulse.slab A ×ˢ univ).indicator (Function.uncurry F) (x,p)

/-- Extension by zero preserves joint measurability. -/
theorem during_meas (m : Measurable (Function.uncurry F)) (A : ℝ) :
    Measurable (Function.uncurry (during A F)) := by
  have k : MeasurableSet (Mild.Pulse.slab A) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  exact m.indicator (k.prod MeasurableSet.univ)

/-- Interior values of the time extension are unchanged. -/
theorem during_eq {x : Spacetime} (h : x ∈ Mild.Pulse.slab A) :
    during A F x = F x := by
  funext p
  rw [during,indicator_of_mem (show (x,p) ∈ Mild.Pulse.slab A ×ˢ univ
    from ⟨h,mem_univ _⟩)]
  rfl

/-- The physical box survives transport to a fixed time slab even when
the actual pulse ends earlier. -/
theorem during_bound (r : Mild.Pulse.Represents A i f (Function.uncurry F))
    (m : Measurable (Function.uncurry F))
    (b : 0 ≤ B) (a : ∀ t ∈ Icc 0 A, ∀ᵐ x : Space, ∀ᵐ v : Space, f t (x,i,v) ∈ Icc 0 B)
    (L : ℝ) :
    ∀ᵐ z ∂volume.prod (Average.ν L), during A F z.1 z.2 ∈ Icc 0 B := by
  have k : MeasurableSet (Mild.Pulse.slab A) :=
    measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ Space).measurable
  have d := representative_ceiling r m a k (Subset.refl _) L
  rw [Measure.restrict_prod_eq_prod_univ,ae_restrict_iff' (k.prod MeasurableSet.univ)] at d
  filter_upwards [d] with z w
  change (Mild.Pulse.slab A ×ˢ univ).indicator (Function.uncurry F) z ∈ Icc 0 B
  by_cases h : z ∈ Mild.Pulse.slab A ×ˢ univ
  · rw [indicator_of_mem h]
    exact w h
  · rw [indicator_of_notMem h]
    exact ⟨le_rfl,b⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
