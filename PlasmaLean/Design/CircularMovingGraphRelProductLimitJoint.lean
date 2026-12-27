/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitSpace

/-! # Measurable L¹ cells from joint kinetic representatives -/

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

variable {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {P : Parameters} {s : Sensors} {R : ℝ} {U : ℕ → X → Mild.Cell} {u : X → Mild.Cell}
    {f : Fin 6 → X → Space → ℝ}

namespace RegionalLimit

/-- Strong measurability can be checked on distances to fixed fibers
because the L¹ space has a countable base. -/
theorem dist_meas (h : ∀ v, Measurable (fun x => dist (u x) v)) :
    StronglyMeasurable u := by
  let : Fact ((1:ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let := borel Mild.Cell
  have : BorelSpace Mild.Cell := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose r pr ir using fun x : s => Metric.isOpen_iff.mp hs x.val x.property
  let w (x : s) := Metric.ball x.val (r x)
  obtain ⟨t,ct,et⟩ := TopologicalSpace.isOpen_iUnion_countable w (fun _ => Metric.isOpen_ball)
  have eq : s = ⋃ i, w i :=
    Subset.antisymm (fun x a => mem_iUnion.mpr ⟨⟨x,a⟩,Metric.mem_ball_self (pr _)⟩)
      (iUnion_subset ir)
  rw [eq,← et,preimage_iUnion₂]
  exact MeasurableSet.biUnion ct (fun i _ => measurableSet_lt (h i.val) measurable_const)

/-- Measurable representatives known separately in each species suffice
to prove measurability of the six-species L¹ state. -/
theorem of_joint (m : ∀ i, Measurable (Function.uncurry (f i)))
    (a : ∀ i, ∀ᵐ x ∂σ, (fun p => u x (i,p)) =ᵐ[volume] f i x) :
    AEStronglyMeasurable u σ := by
  classical
  obtain ⟨e,b,c,z⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_all_iff.mpr a))
  have h : StronglyMeasurable (eᶜ.indicator u) := by
    apply dist_meas
    intro v
    let d (i : Fin 6) (x : X) := ∫ p, ‖f i x p - v (i,p)‖
    have g (i : Fin 6) : Measurable (d i) := by
      have j : StronglyMeasurable (Function.uncurry
          (fun x p => ‖f i x p - v (i,p)‖)) :=
        ((m i).sub ((Lp.stronglyMeasurable v).measurable.comp
          (measurable_const.prodMk measurable_snd))).norm.stronglyMeasurable
      exact (j.integral_prod_right (ν := volume)).measurable
    let dec : DecidablePred (fun x => x ∈ e) := fun _ => Classical.propDecidable _
    have k := @Measurable.piecewise _ _ e _ _ _ _ dec c
      (measurable_const (a := dist (0 : Mild.Cell) v))
      (Finset.univ.measurable_fun_sum (fun i _ => g i))
    refine Eq.mp (congrArg Measurable (funext ?_)) k
    intro x
    by_cases l : x ∈ e
    · rw [piecewise_eq_of_mem _ _ _ l,indicator_of_notMem (notMem_compl_iff.mpr l)]
    have y := not_not.mp (mt (@b x) l)
    rw [piecewise_eq_of_notMem _ _ _ l,indicator_of_mem (mem_compl l),dist_eq_norm,
      L1.norm_eq_integral_norm,integral_prod _ (L1.integrable_coeFn (u x-v)).norm,integral_count]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [species_ae (Lp.coeFn_sub (u x) v) i,y i] with p w j
    rw [w,Pi.sub_apply,j]
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [show ∀ᵐ x ∂σ, x ∉ e from ae_iff.mpr (by simpa using z)] with x l
  exact indicator_of_mem (mem_compl l) _

end RegionalLimit

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
