/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialField

/-! # All-time representatives on the operating window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
namespace Observed
variable {W : Set Space} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {K : ℝ}

/-- Clipping chooses representatives on exceptional sets. Every time slice
still agrees with the Maxwell field on the observation region. -/
theorem of_bound (mh : Measurable H) (hk : 0 ≤ K)
    (c : Continuous (forced U (fun s => -J s)))
    (a : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      Bound W H K (forced U (fun s => -J s) t)) :
    ∃ d : Observed W U H J K, d.Every := by
  obtain ⟨Y,m,e⟩ := maxwell_rep c.stronglyMeasurable
  let E := fun t x => clip K (readE (Y t x))
  let B := fun t x => clip K (readB (Y t x) + H x)
  have me : Measurable (Function.uncurry E) :=
    (clip_meas K).comp (readE.continuous.measurable.comp m)
  have mb : Measurable (Function.uncurry B) :=
    (clip_meas K).comp ((readB.continuous.measurable.comp m).add (mh.comp measurable_snd))
  have q : ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x, x ∈ meterSet W →
      let Z := forced U (fun s => -J s) t x
      E t x = readE Z ∧ B t x = readB Z + H x := by
    intro t ht
    filter_upwards [extend_bound c a t ht,e t] with x b l i
    dsimp [E,B]
    simp only [← l,clip,ite_eq_left (b i).1,ite_eq_left (b i).2,and_self]
  refine ⟨⟨E,B,me,mb,hk,fun _ _ => ⟨clip_bound hk _,clip_bound hk _⟩,?_⟩,q⟩
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => q t (Ioc_subset_Icc_self ht)

end Observed

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
