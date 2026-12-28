/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialState

/-! # Closedness of field ceilings under strong Maxwell evolution -/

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

/-- Required at every time by the Gauss tests. -/
def Every (d : Observed W U H J K) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 10, ∀ᵐ x, x ∈ meterSet W →
    let Y := forced U (fun s => -J s) t x
    d.E t x = readE Y ∧ d.B t x = readB Y + H x

def Bound (W : Set Space) (H : Space → Space) (K : ℝ) (Y : MaxwellGroup.State) :=
  ∀ᵐ x, x ∈ meterSet W → ‖readE (Y x)‖ ≤ K ∧ ‖readB (Y x) + H x‖ ≤ K

theorem closed_bound : IsClosed {Y | Bound W H K Y} := by
  apply IsSeqClosed.isClosed
  intro Y A h e
  obtain ⟨n,_,l⟩ := (tendstoInMeasure_of_tendsto_Lp e).exists_seq_tendsto_ae
  have h' : ∀ j, Bound W H K (Y (n j)) := fun j => h _
  filter_upwards [ae_all_iff.mpr h',l] with x b hx i
  exact ⟨le_of_tendsto ((readE.continuous.tendsto _).comp hx).norm
    (Eventually.of_forall fun j => (b j i).1),le_of_tendsto
    (((readB.continuous.tendsto _).comp hx).add tendsto_const_nhds).norm
    (Eventually.of_forall fun j => (b j i).2)⟩

theorem extend_bound {Y : ℝ → MaxwellGroup.State} (c : Continuous Y)
    (a : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), Bound W H K (Y t)) :
    ∀ t ∈ Icc (0:ℝ) 10, Bound W H K (Y t) := by
  have d := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp a)
  have k := (closed_bound (W := W) (H := H) (K := K)).preimage c
  rw [← closure_Ioo (by norm_num : (0:ℝ) ≠ 10)]
  apply closure_minimal _ k
  intro x hx
  rw [← k.closure_eq,_root_.mem_closure_iff]
  intro U op u
  obtain ⟨y,⟨j,m⟩,l⟩ := d.inter_open_nonempty _ (op.inter isOpen_Ioo) ⟨x,u,hx⟩
  exact ⟨y,j,l (Ioo_subset_Ioc_self m)⟩

def clip (K : ℝ) (x : Space) := if ‖x‖ ≤ K then x else 0

theorem clip_bound (hk : 0 ≤ K) (x : Space) : ‖clip K x‖ ≤ K := by
  unfold clip
  split
  · assumption
  simpa using hk

theorem clip_meas (K : ℝ) : Measurable (clip K) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

end Observed

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
