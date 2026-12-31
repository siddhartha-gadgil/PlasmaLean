/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallExpContact

/-! # Restricting a thermal martingale to events known from the start -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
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
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

namespace Process

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
  {χ : Space → ℝ} {g : State → ℝ} {u : Transition.Jet State} {A : ℝ}

open Matched.Resolved

variable {E : Measure Book} {B C F K : ℝ} {ψ : Space → ℝ}

variable {G : Set Book}

theorem fixed_sub [IsFiniteMeasure P] {M : I → Book → ℝ}
    (h : Martingale M available P) (g : ∀ t : I, MeasurableSet[available t] G) :
    Submartingale M available (P.restrict G) := by
  refine submartingale_of_setIntegral_le h.stronglyAdapted
    (fun t => (h.integrable t).restrict) ?_
  intro t s e F j
  rw [Measure.restrict_restrict (available.le t F j)]
  exact (h.setIntegral_eq e (j.inter (g t))).le

theorem fixed_law [IsFiniteMeasure P] {M : I → Book → ℝ}
    (h : Martingale M available P) (g : ∀ t : I, MeasurableSet[available t] G) :
    Martingale M available (P.restrict G) := by
  refine martingale_iff.mpr ⟨?_,fixed_sub h g⟩
  simpa only [neg_neg] using (fixed_sub h.neg g).neg

theorem known_start {A : Set Space} (m : MeasurableSet A) (t : I) :
    MeasurableSet[available t] {z : Book | (z first).2.1 ∈ A} := by
  have a : Measurable[available t] (fun z : Book => z first) :=
    (current_known first).mono (observed_le (by rw [instant_first]; exact t.property.1)) le_rfl
  exact a.snd.fst m

theorem corrected_start (p : Process D y i P) (h : u ∈ tests y i)
    (g : ∀ t : I, MeasurableSet[available t] G)
    (q : ∀ᵐ z ∂P.restrict G, u.1 (z first) ≤ C) (t : I) :
    (∫ z, realCorrected u t z ∂P.restrict G) ≤ P.real G * C := by
  have := p.finite
  let j : I := ⟨0,by norm_num [I]⟩
  have v := (p.equation _ h).1.setIntegral_eq (show j ≤ t from t.property.1) (g j)
  rw [← v,← smul_eq_mul,← setIntegral_const]
  apply integral_mono_ae ((p.equation _ h).1.integrable j).restrict (integrable_const _)
  filter_upwards [ae_restrict_of_ae p.histories,
    ae_restrict_of_ae (p.equation _ h).2,q] with z r a w
  have k : travel z 0 = z first := by simpa only [instant_first] using r.2.1 first
  rw [a.1,compensatedAt]
  simpa only [j,k,along,Ioc_self,empty_inter,setIntegral_empty,sub_zero] using w

theorem start_hits (p : Process D y i P) (d : Regular D) (h : u ∈ tests y i)
    (n : ∀ z ∈ chamber D y i 0 10, 0 ≤ u.1 z)
    (f : ∀ᵐ z ∂occupied D y i 0 10, u.2.1 z ≤ 0)
    (w : ∀ z ∈ chamber D y i 0 10, z.2.1 ∈ U → 1 ≤ u.1 z)
    (g : ∀ t : I, MeasurableSet[available t] G)
    (q : ∀ᵐ z ∂P.restrict G, u.1 (z first) ≤ C) :
    (P.restrict G).real {z | ∃ t ∈ I, particlePosition z t ∈ U} ≤ P.real G * C := by
  have := p.finite
  let b : I := ⟨10, by norm_num [I]⟩
  refine le_trans ?_ (p.corrected_start h g q b)
  refine le_trans ?_ (show (∫ z, realCorrected u b z + 0 ∂P.restrict G) ≤ _ by simp)
  refine Stopping.contact (X := fun a z => u.1 (travel z a.val)) (fixed_law (p.equation _ h).1 g)
    (integrable_const (0:ℝ)) (fun t => t.property.2) ?_ ?_ ?_ ?_ ?_
  · exact fun t => (regularity d h).1.measurable.comp (p.adapted t).measurable
  · filter_upwards [ae_restrict_of_ae p.histories] with z r
    exact n _ (r.2.2.2.2.2.1 b.val b.property)
  · intro t
    filter_upwards [ae_restrict_of_ae (p.damped d f),
      ae_restrict_of_ae (p.equation _ h).2] with z r a
    rw [add_zero, a.1, compensatedAt]
    linarith only [r.1 t.val]
  · filter_upwards [ae_restrict_of_ae p.histories] with z r
    exact (regularity d h).1.comp (continuousOn_iff_continuous_domRestrict.mp r.1)
  · filter_upwards [ae_restrict_of_ae p.histories] with z r
    rintro ⟨t,j,m⟩
    exact ⟨⟨t,j⟩,w _ (r.2.2.2.2.2.1 t j) m⟩

end Process

end Kinetic
end Gross.Tree
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
