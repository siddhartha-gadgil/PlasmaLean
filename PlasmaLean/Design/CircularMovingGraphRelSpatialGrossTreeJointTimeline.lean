/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointLaunchRecord

/-! # A single filtration before and after a helium conversion -/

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


-- A conversion mark groups four histories with their Wiener drivers.
set_option synthInstance.maxSize 512


open Stochastic

namespace Timeline

variable {s : FourTracks D y b P w α} {q : Helium s} {t v : I} {j : Fin 3}


abbrev Outcome := Quadruple ⊕ Converted

def prior : Outcome → Quadruple := Sum.elim id (Prod.fst ∘ Prod.snd)

theorem prior_meas : Measurable prior := measurable_id.sumElim measurable_snd.fst

theorem past_mono (e : t ≤ v) : Renewal.past t ≤ Renewal.past v := by
  have a : @Measurable Piece Enlarged (Renewal.past v) (enlargedPast t) Prod.fst :=
    (parent v).mono le_rfl (enlargedPast.mono e)
  have b : Measurable[Renewal.past v] (fun z : Piece => min z.2.2 t.val) := by
    have h := (censored v).min (measurable_const (a:=t.val))
    simpa only [min_assoc,min_eq_right (show t.val ≤ v.val from e)] using h
  exact (a.prodMk ((start_meas v).prodMk b)).comap_le

@[instance_reducible] def early (t : I) :=
  (inferInstance : MeasurableSpace WithNeutron).prod (Renewal.past t)

/-- Events use the same decision on both branches until the fast
endpoint has been passed. Afterwards, all earlier histories and the
thermal past are available. The endpoint itself is treated from the left. -/
@[instance_reducible] def visible (t : I) : MeasurableSpace Outcome where
  MeasurableSet' E := MeasurableSet[early t] (Sum.inl ⁻¹' E) ∧
    MeasurableSet[Helium.history t] (Sum.inr ⁻¹' E) ∧
    ∀ z : Converted, t.val ≤ z.2.1.2.2.2 → (Sum.inr z ∈ E ↔ Sum.inl z.2.1 ∈ E)
  measurableSet_empty :=
    ⟨@MeasurableSet.empty _ (early t),@MeasurableSet.empty _ (Helium.history t),fun _ _ => Iff.rfl⟩
  measurableSet_compl _ h :=
    ⟨h.1.compl,h.2.1.compl,fun z e => not_congr (h.2.2 z e)⟩
  measurableSet_iUnion f h := by
    simp only [preimage_iUnion,mem_iUnion]
    exact ⟨MeasurableSet.iUnion fun n => (h n).1,
      MeasurableSet.iUnion fun n => (h n).2.1,fun z e => exists_congr fun n => (h n).2.2 z e⟩

theorem early_le (t : I) : early t ≤ (inferInstance : MeasurableSpace Quadruple) :=
  MeasurableSpace.prod_mono le_rfl (past_le t)

def history : Filtration I (inferInstance : MeasurableSpace Outcome) where
  seq := visible
  mono' _ _ h _ e :=
    ⟨MeasurableSpace.prod_mono le_rfl (past_mono h) _ e.1,
      Helium.history.mono h _ e.2.1,fun z k => e.2.2 z (le_trans h k)⟩
  le' t _ e := measurableSet_sum_iff.mpr
    ⟨early_le t _ e.1,Helium.history.le t _ e.2.1⟩

/-- An earlier observation on histories for which the alpha is born. -/
structure Observed (t : I) (E : Set Outcome) : Prop where
  knows : MeasurableSet[history t] E
  begun : ∀ z ∈ E, (prior z).2 ∈ Launch.begun t

theorem Observed.start {E : Set Outcome} (e : Observed t E) :
    Launch.Knows t (Sum.inl ⁻¹' E) := ⟨e.knows.1,fun _ h => e.begun _ h⟩

end Timeline

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
