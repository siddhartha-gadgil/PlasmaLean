/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointNeutralConditional

/-! # Attach the neutron trajectory with both reactants fully known -/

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


set_option synthInstance.maxSize 256

variable (s : FourTracks D y b P w α)


/-- Raw reaction and neutron entry laws fix the same measure on the
normalized phase space. No weak equation is conditioned on a future
endpoint of the neutron. -/
theorem FourTracks.neutron_entries :
    (started s.nLaw).map initialPhase = s.incoming.map (phaseN ∘ event) := by
  have m : Measurable event := measurable_fst.fst
  rw [← s.neutronPaths.paths,← s.neutronPaths.previous,
    Measure.map_map initialPhase_meas measurable_snd,
    Measure.map_map (phaseN_meas.comp m) measurable_fst]
  exact (Measure.map_congr s.neutronPaths.contact).symm

theorem FourTracks.neutron_prior (d : Regular D)
    (v : ∀ᵐ x, (s.nSystem.u 3).number 0 x = 0) :
    ∃ N, JoinedNeutron s.incoming s.nLaw N ∧
      Tags.Conditional s.nSystem 3 s.nDriver (N.map Prod.swap) := by
  have := s.participants.finite
  have := s.neutron.finite
  have : StandardBorelSpace Book := inferInstance
  have : StandardBorelSpace Stochastic.WienerTriple := inferInstance
  have : StandardBorelSpace Enlarged := inferInstance
  have : StandardBorelSpace Mark := inferInstance
  have : StandardBorelSpace Linked := inferInstance
  have : Nonempty Book := inferInstance
  have : Nonempty Stochastic.WienerTriple := inferInstance
  have : Nonempty Enlarged := inferInstance
  have : Nonempty Draw := by
    obtain ⟨x,_⟩ := (ae_of_all (trials (by norm_num : (15:ℝ) ∈ Icc 15 15.01)) fun _ => True.intro).exists
    exact ⟨x⟩
  have : Nonempty Mark := inferInstance
  have : Nonempty Linked := inferInstance

  have e := started_all d s.neutron v
  have h := s.neutron_entries
  rw [e] at h
  have m : Measurable event := measurable_fst.fst
  obtain ⟨K,k,l,j⟩ := tag_law (phaseN_meas.comp m) h
  let N := (tagged s.nLaw K).map Prod.swap
  have := tagged_finite s.nLaw K
  have b : StartsAt s.incoming s.nLaw (phaseN ∘ event) N := by
    refine ⟨by unfold N; infer_instance,?_,?_,?_⟩
    · unfold N
      rw [Measure.map_map measurable_fst measurable_swap]
      exact l
    · unfold N
      rw [Measure.map_map measurable_snd measurable_swap,e]
      exact tagged_fst
    · unfold N
      rw [ae_map_iff (μ:=tagged s.nLaw K) (p:=fun z : WithNeutron => (phaseN ∘ event) z.1 = entryState z.2.1)
        measurable_swap.aemeasurable (measurableSet_eq_fun
          ((phaseN_meas.comp m).comp measurable_fst) (initialPhase_meas.comp measurable_snd))]
      exact j.mono fun z a => a.symm
  refine ⟨N,⟨b,?_⟩,?_⟩
  · have r : ∀ᵐ x ∂started s.nLaw, (exitState x.1).1 = 10 := by
      rw [← s.neutronPaths.paths]
      exact ae_map_iff measurable_snd.aemeasurable
        (measurableSet_eq_fun (exit_meas.comp measurable_fst).fst measurable_const)
        |>.mpr (s.neutronPaths.birth.mono fun _ x => x.2.2.2)
    rw [← b.paths] at r
    filter_upwards [b.depart d s.neutron,ae_of_ae_map measurable_snd.aemeasurable r] with u l z
    refine ⟨l.1,l.2.1.trans_eq z,?_,z⟩
    have a : travel u.2.1 (event u.1).1 = normalize (read Local.neutron (event u.1)) :=
      l.2.2.2
    rw [a,unscale_normalize]
  · unfold N
    rw [Measure.map_map measurable_swap measurable_swap,
      show Prod.swap ∘ Prod.swap = (id : Enlarged × Linked → _) from rfl,Measure.map_id]
    exact Tags.conditional s.neutron
end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
