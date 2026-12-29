/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartKineticPast

/-! # A test increment at the truncated kinetic observation times -/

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

theorem clock_support : ∀ᵐ u ∂clock, u ∈ I := by
  apply ae_add_measure_iff.mpr
  refine ⟨(withDensity_absolutelyContinuous _ _).ae_le ?_,?_⟩
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le,h.2⟩
  have e : ∀ᵐ t ∂survival 10 • Measure.dirac (10:ℝ), t = 10 := by simp [ae_iff]
  exact e.mono fun t h => h.symm ▸ (show (10:ℝ) ∈ I from ⟨by norm_num,le_rfl⟩)

def stepJet (u : Transition.Jet State) (j k : I) (x : Arc) :=
  compensatedAt u (min k.val x.2) x.1.1 - compensatedAt u (min j.val x.2) x.1.1

set_option maxHeartbeats 800000 in
theorem stepJet_meas (d : Regular D) (l : u₁ ∈ Kinetic.tests y i) (j k : I) :
    Measurable (stepJet u₁ j k) := by
  let f : Arc → Renewal.Piece := fun x => (x.1,0,x.2)
  have m : Measurable f := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have e : stepJet u₁ j k = changeOn (compensatedAt u₁) j k ∘ f := rfl
  rw [e]
  exact (change_meas (test_joint d l) j k).comp m

theorem stepJet_zero (u : Transition.Jet State) (e : j ≤ k) {x : Arc}
    (l : x.2 ≤ j.val) : stepJet u j k x = 0 := by
  rw [stepJet,min_eq_right (l.trans (show j.val ≤ k.val from e)),min_eq_right l,sub_self]

theorem tagged_books (p : Uniformized D y i a F U) (G : Kernel State Run) [IsMarkovKernel G] :
    MeasurePreserving (fun x : Enlarged × Run => x.1.1) (tagged F G) F :=
  let _ := p.sde.finite
  ⟨measurable_fst.fst,(Measure.map_map measurable_fst measurable_fst).symm.trans
    (by rw [tagged_fst,p.sde.projection])⟩

theorem Uniformized.integrable_step (p : Uniformized D y i a F U) (d : Regular D)
    (l : u₁ ∈ Kinetic.tests y i) (j k : I) (G : Kernel State Run) [IsMarkovKernel G] :
    Integrable (fun z : Drawn => stepJet u₁ j k (pairAt z).1) ((tagged F G).prod clock) := by
  have := p.sde.finite
  have := tagged_finite F G
  obtain ⟨H,b,h⟩ := test_envelope d p.sde.toProcess (show u₁ ∈ Kinetic.tests (system y) i from l)
  have g := tagged_books p G
  have m := ((g.integrable_comp b.aestronglyMeasurable).mpr b).comp_fst clock
  apply (m.add m).mono' ((stepJet_meas d l j k).comp pairAt_meas.fst).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (g.quasiMeasurePreserving.ae h),
    Measure.quasiMeasurePreserving_snd.ae clock_support] with z q v
  have t (s : I) : min s.val z.2 ∈ I :=
    ⟨le_min s.property.1 v.1,(min_le_left ..).trans s.property.2⟩
  exact (norm_sub_le _ _).trans (add_le_add (q _ (t k)) (q _ (t j)))
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
