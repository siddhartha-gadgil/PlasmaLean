/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitPulse

/-! # Identification of the stopped cells with the actual pulse -/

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

variable {R T : ℝ} {f : ℝ → Total} {F : Fin 6 → Spacetime → Space → ℝ}

/-- A representative need only match a stopped cell on its momentum ball.
The canonical extension recovers the entire L¹ equivalence class. -/
theorem cellOf_eq {v : Mild.Cell} {g : Fin 6 → Space → ℝ}
    (r : ∀ i, g i =ᵐ[Average.ν R] fun p => v (i,p))
    (a : ∀ᵐ y ∂μ, y.2 ∉ closedBall (0:Space) R → v y = 0) :
    cellOf R g = v := by
  have j : crop R (Function.uncurry g) =ᵐ[μ] ⇑v := by
    apply all_species_ae
    intro i
    filter_upwards [species_ae a i,
      (ae_restrict_iff' measurableSet_closedBall).mp (r i)] with p h d
    by_cases b : p ∈ closedBall (0:Space) R
    · rw [crop,indicator_of_mem (show (i,p) ∈ allSlots R from ⟨mem_univ _,b⟩)]
      exact d b
    · rw [crop,indicator_of_notMem (show (i,p) ∉ allSlots R from fun k => b k.2),h b]
  have l := (L1.integrable_coeFn v).congr j.symm
  rw [cellOf,dite_eq_left l]
  exact Lp.ext (l.coeFn_toL1.trans j)

/-- On the actual pulse, for a.e. time and a.e. position, the cell
obtained by extension is the cell used by the positive evolution. -/
theorem pulse_cell (r : ∀ i, Mild.Pulse.Represents T i f (Function.uncurry (F i)))
    (cap : ∀ t ∈ Icc 0 T, ∀ᵐ y ∂Flight.Species.ν, y.2.2 ∉ closedBall 0 R → f t y = 0) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
      cellsOf R F (WithLp.toLp 2 (t,x)) = atPoint (f t) x := by
  filter_upwards [ae_all_iff.mpr r,ae_restrict_mem measurableSet_Ioc] with t h d
  filter_upwards [ae_all_iff.mpr h,RelFiber.curry_ae ENNReal.one_ne_top (f t),
    Measure.ae_ae_of_ae_prod (cap t (Ioc_subset_Icc_self d))] with x k g a
  apply cellOf_eq
  · intro i
    apply ae_restrict_of_ae
    filter_upwards [k i,species_ae g i] with p d e
    exact d.trans e.symm
  filter_upwards [a,g] with y e l m
  rw [atPoint,l]
  exact e m

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
