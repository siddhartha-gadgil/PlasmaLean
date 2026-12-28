/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockRound

/-! # Countable detection of an exit from an open region -/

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
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


/-- A path touching the boundary only at an irrational instant is
detected by arbitrarily small distances sampled at rational times.
Clamping keeps every test inside the remaining pulse. -/
theorem hit_iff {X : ℝ → Space} (c : Continuous X) (hs : s ∈ I)
    (o : IsOpen A) (ne : Aᶜ.Nonempty) :
    exited A s X ↔ X s ∈ A ∧ ∀ n : ℕ, ∃ q : ℚ,
      infDist (X (middle s 10 q)) Aᶜ < 1/((n:ℝ)+1) := by
  constructor
  · rintro ⟨_,hx,t,ht,st,out⟩
    refine ⟨hx,fun n => ?_⟩
    have u : Continuous (fun v : ℝ => infDist (X (middle s 10 v)) Aᶜ) :=
      (continuous_infDist_pt _).comp (c.comp (by unfold middle; fun_prop))
    apply Rat.denseRange_cast.exists_mem_open (isOpen_lt u continuous_const)
    refine ⟨t,?_⟩
    change infDist (X (middle s 10 t)) Aᶜ < 1/((n:ℝ)+1)
    rw [middle,max_eq_right st,min_eq_right ht.2,
      infDist_zero_of_mem (show X t ∈ Aᶜ from out)]
    positivity
  rintro ⟨hx,k⟩
  obtain ⟨t,ht,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs.2)
    ((continuous_infDist_pt Aᶜ).comp c).continuousOn
  refine ⟨hs,hx,t,⟨hs.1.trans ht.1,ht.2⟩,ht.1,?_⟩
  intro h
  have p : 0 < infDist (X t) Aᶜ :=
    (o.isClosed_compl.notMem_iff_infDist_pos ne).mp (notMem_compl_iff.mpr h)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt p
  obtain ⟨q,hq⟩ := k n
  exact (hq.trans hn).not_ge (m (show middle s 10 q ∈ Icc s 10 from
    ⟨le_min hs.2 (le_max_left _ _),min_le_left _ _⟩))

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {B E : Y → ℝ} {X : Y → ℝ → Space}


theorem SpatialLaw.exit_meas (h : SpatialLaw D ρ S μ B E X)
    (o : IsOpen A) {u : Y → ℝ} (m : Measurable u) (e : ∀ y, u y ∈ I) :
    MeasurableSet {y | exited A (u y) (X y)} := by
  by_cases ne : Aᶜ.Nonempty
  · have l (v : Y → ℝ) (q : Measurable v) : Measurable (fun y => X y (v y)) :=
      h.joint.comp (q.prodMk measurable_id)
    simp only [fun y => hit_iff (h.motion y).continuous (e y) o ne,ofPred_and,ofPred_forall,
      ofPred_exists]
    apply MeasurableSet.inter (o.measurableSet.preimage (l u m))
    apply MeasurableSet.iInter
    intro n
    apply MeasurableSet.iUnion
    intro q
    exact measurableSet_lt ((continuous_infDist_pt _).measurable.comp
      (l (fun y => middle (u y) 10 q) (by unfold middle; fun_prop))) measurable_const
  have p : A = univ := eq_univ_of_forall fun x => of_not_not fun j => ne ⟨x,j⟩
  simp [p,exited]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
