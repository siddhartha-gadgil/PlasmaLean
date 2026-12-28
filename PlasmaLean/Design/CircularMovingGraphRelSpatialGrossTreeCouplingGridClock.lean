/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridElapsed

/-! # Lebesgue occupation time on each full-history fibre -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}

/-- If a bounded occupation uses the whole lifetime, every Borel time
window receives exactly its Lebesgue length inside that lifetime. -/
theorem Capacity.exact {M : Measure State} [IsFiniteMeasure M] (h : Capacity M)
    (v : r ∈ I) (w : s ∈ I) (l : r ≤ s)
    (k : ∀ᵐ x ∂M, x.1 ∈ Ioc 0 10 ∩ Icc r s) (m : M univ = ENNReal.ofReal (s-r)) :
    M.map Prod.fst = volume.restrict (Ioc r s) := by
  apply Measure.ext_of_Iic
  intro t
  let u := max r (min s t)
  have a : r ≤ u := le_max_left _ _
  have b : u ≤ s := max_le l (min_le_left _ _)
  have e : u ∈ I := ⟨v.1.trans a,b.trans w.2⟩
  let V := (Prod.fst : State → ℝ) ⁻¹' Iic t
  have j : M V ≤ ENNReal.ofReal (u-r) := by
    apply h.window v e a
    filter_upwards [k] with x z
    intro g
    exact ⟨z.1.1,z.2.1,(le_min z.2.2 g).trans (le_max_right _ _)⟩
  have q : M Vᶜ ≤ ENNReal.ofReal (s-u) := by
    apply h.window e w b
    filter_upwards [k] with x z
    intro g
    have d : t < x.1 := lt_of_not_ge g
    exact ⟨z.1.1,max_le z.2.1 ((min_le_right _ _).trans d.le),z.2.2⟩
  have eq : M V = ENNReal.ofReal (u-r) := by
    refine le_antisymm j ((ENNReal.add_le_add_iff_right
      (ENNReal.ofReal_ne_top (r:=s-u))).mp ?_)
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr a) (sub_nonneg.mpr b),
      show u-r + (s-u) = s-r by ring,← m,
      ← measure_add_measure_compl (show MeasurableSet V from measurable_fst measurableSet_Iic)]
    exact add_le_add le_rfl q
  rw [Measure.map_apply measurable_fst measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic,inter_comm,Ioc_inter_Iic,Real.volume_Ioc,eq]
  change ENNReal.ofReal (max r (min s t) - r) = ENNReal.ofReal (min s t - r)
  rw [← max_sub_sub_right,sub_self,ENNReal.ofReal_max,ENNReal.ofReal_zero,zero_max]

variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable {J : Kernel Book State}
variable (p : Ledger D y i univ P Q)
include p

variable [IsFiniteKernel J] (d : P ⊗ₘ J = Q)
include d

/-- The occupation kernel conditioned on the *complete* observed history
has exactly the Lebesgue clock on its own birth-to-removal interval. -/
theorem clock : ∀ᵐ z ∂P, (J z).map Prod.fst =
    volume.restrict (Ioc (z first).1 (z last).1) := by
  filter_upwards [p.fibres d,p.inside,p.ordered,
    p.clipped_exact d (first_le last)] with z h k l j
  apply h.1.exact (k first).1 (k last).1 (l _ _ (first_le last)).1.1 h.2
  rw [instant_first,instant_last] at j
  have t : ∀ᵐ x ∂J z, x ∈ slot 0 10 := h.2.mono fun _ v => v.1
  have e : (J z) univ = J z (slot 0 10) := by
    calc
      _ = (J z).restrict (slot 0 10) univ := by rw [Measure.restrict_eq_self_of_ae_mem t]
      _ = _ := by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact e.trans j

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
