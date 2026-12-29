/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartRecall

/-! # Observability of the integrated generator up to the physical clock -/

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

namespace Kinetic.Joint
open ProbabilityTheory
open scoped ProbabilityTheory
open Rel.Kernel.Local Rel.Transfer
open Rel.Kernel.Local.Reaction (Outlet takeD takeT outlet_D outlet_T draws)
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic

open Renewal

variable {D W : Set Space} {y z : SI.System W} {i : Fin 4} {P : Parameters} {b : Calibrated}
    {w : ℝ → Space → Mild.Cell} {κ M L : ℝ} {a : State → ℝ}
    {F : Measure Book} {U : Fin 3 → I → Enlarged → ℝ}


variable {A : PhaseMoment.Field Space} {α : Fin 6 → ℝ} {u : Mild.Cell}


namespace Restart

variable {a₁ a₂ : ℝ → ℝ} {h : Space → ℝ} {c : Cuts.Capped W}


open Stochastic

variable {t : ℝ} {B : Set Enlarged} {f : State → ℝ≥0∞}


open Gross
set_option synthInstance.maxSize 256


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

theorem truncation_meas (r : Arc) (j : I) :
    Measurable[kineticHistory r j] (fun h => min j.val (finish h)) := by
  refine measurable_of_Iio ?_
  intro c
  change MeasurableSet[kineticHistory r j] {h | min j.val (finish h) < c}
  by_cases l : j.val < c
  · have b : {h | min j.val (finish h) < c} = univ :=
      eq_univ_of_forall fun _ => (min_le_left ..).trans_lt l
    rw [b]
    exact MeasurableSet.univ
  simp only [min_lt_iff,l,false_or]
  refine ⟨measurableSet_lt finish_meas measurable_const,∅,
    ⟨⟨MeasurableSet.empty,fun _ _ _ _ _ _ => Iff.rfl⟩,
      fun _ _ => @MeasurableSet.empty _ (Tags.past Run j)⟩,?_⟩
  intro h b n k z
  rw [b.right k] at z
  exact iff_false_intro (((le_of_not_gt l).trans z).trans
    ((b.mono k le_rfl).trans_eq b.end_time.symm)).not_gt

theorem debit_aux {Ω : Type} [MeasurableSpace Ω] {b e : Ω → ℝ} {p : Ω → ℝ → State}
    (mb : Measurable b) (me : Measurable e) (mp : Measurable (Function.uncurry p))
    (mg : Measurable g) :
    Measurable (fun h => ∫ t in Ioc (b h) (e h), g (p h t)) := by
  let A := {z : Ω × ℝ | z.2 ∈ Ioc (b z.1) (e z.1)}
  have m : MeasurableSet A := (measurableSet_lt (mb.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (me.comp measurable_fst))
  have l : Measurable (fun h => ∫ t, A.indicator (g ∘ Function.uncurry p) (h,t)) :=
    (StronglyMeasurable.integral_prod_right
      (f:=fun h t => A.indicator (g ∘ Function.uncurry p) (h,t))
      ((mg.comp mp).indicator m).stronglyMeasurable).measurable
  convert! l using 1
  funext h
  rw [← integral_indicator measurableSet_Ioc]
  rfl

theorem Complete.debit_known (q : Complete D y i a J F U r Q) (j : I) (mg : Measurable g) :
    Measurable[physicalHistory r Q j] (fun h => debit g h j.val) := by
  refine history_version (g:=fun h => ∫ t in Ioc (birth h) (min j.val (finish h)),
    g (travel (prefixBook j h) t)) (debit_aux (p:=phase) birth_meas
      (measurable_const.min finish_meas) phase_meas mg) ?_ ?_
  · let : MeasurableSpace Run := kineticHistory r j
    exact debit_aux (p:=fun h => travel (prefixBook j h)) (kinetic_initial r j).fst
      (truncation_meas r j) (recovered_meas.comp
        (((prefixBook_meas r j).comp measurable_fst).prodMk measurable_snd)) mg
  filter_upwards [q.dynamics] with h d
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro t e
  dsimp only
  rw [d.recall (j:=j) ⟨d.interval.1.le.trans e.1.le,e.2.trans (min_le_left ..)⟩]
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
