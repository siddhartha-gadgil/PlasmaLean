/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLiving

/-! # Averaging the rejection mark along a fixed piece -/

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

namespace Renewal

variable {D W : Set Space} {y : SI.System W} {i : Fin 4} {F : Measure Book}
    {U : Fin 3 → I → Enlarged → ℝ}

variable {r : State → ℝ} {μ : Measure Piece} {t : ℝ}


variable {S : Set State}

def value (r : State → ℝ) (S : Set State) := S.indicator (fun x => ENNReal.ofReal (r x))

def charge (r : State → ℝ) (S : Set State) (t : ℝ) :=
  (live t).indicator (fun z => value r S (atTime t z))

theorem charge_meas (m : Measurable r) (s : MeasurableSet S) :
    Measurable (fun z : ℝ × Piece => charge r S z.1 z.2) := by
  let B := {z : ℝ × Piece | z.2 ∈ live z.1}
  have b : MeasurableSet B := (measurableSet_le measurable_snd.snd.fst measurable_fst).inter
    (measurableSet_le measurable_fst measurable_snd.snd.snd)
  have a : Measurable (fun z : ℝ × Piece => atTime z.1 z.2) :=
    recovered_meas.comp (measurable_snd.fst.fst.prodMk measurable_fst)
  exact ((m.ennreal_ofReal.indicator s).comp a).indicator b

def visits (r : State → ℝ) (S : Set State) := crossing ⁻¹' S ∩ accepts r

theorem visits_meas (m : Measurable r) (s : MeasurableSet S) :
    MeasurableSet (visits r S) := (crossing_meas s).inter (accepts_meas m)

theorem section_time (r : State → ℝ) (b : ∀ x, r x ≤ 3)
    (S : Set State) (z : Piece) (t : ℝ) :
    (volume.restrict (Ioc (0:ℝ) 3)) ((fun p : ℝ => ((t,p),z)) ⁻¹' visits r S) =
      charge r S t z := by
  by_cases k : z ∈ live t
  · rw [charge,indicator_of_mem k,value]
    by_cases h : atTime t z ∈ S
    · rw [indicator_of_mem h]
      have a : ((fun p : ℝ => ((t,p),z)) ⁻¹' visits r S) = Iic (r (atTime t z)) := by
        ext p
        simp only [visits,mem_preimage,mem_inter_iff,crossing,accepts,mem_ofPred_eq,k,h,true_and]
        rfl
      rw [a,Measure.restrict_apply measurableSet_Iic,
        show Iic (r (atTime t z)) ∩ Ioc (0:ℝ) 3 = Ioc 0 (r (atTime t z)) from by
          ext p; exact ⟨fun q => ⟨q.2.1,q.1⟩,fun q => ⟨q.2,q.1,q.2.trans (b _)⟩⟩,
        Real.volume_Ioc,sub_zero]
    rw [indicator_of_notMem h]
    simp [visits,preimage,accepts,crossing,h]
  rw [charge,indicator_of_notMem k]
  simp [visits,preimage,accepts,k]

end Renewal
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
