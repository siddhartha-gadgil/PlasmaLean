/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeJointRestartGenealogyLaboratory

/-! # Activating a thermal martingale only after the observed conversion -/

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
set_option synthInstance.maxSize 512


variable {K : Choice} {Q : Measure Run} {J : Measure State} {r : Arc}

variable {G : Kernel State Run} [IsMarkovKernel G] {μ : Measure Arc} {E : Set Visit}

variable {s v u₀ : ℝ} {T : Set Run} {h₀ : Run} {n m : ℕ}

variable {j k : I} {u₁ : Transition.Jet State} {X : ℝ → Book → ℝ}

variable {g : State → ℝ} {H : Measure Run}

namespace Genealogy

variable {Y : Type} [mY : MeasurableSpace Y] {G₀ : Kernel State Y} [IsMarkovKernel G₀]
    {μ₀ : Measure Book} {M₀ : I → Book → ℝ} {g₀ : Book × Y → ℝ}


variable {σ : FourTracks D y b P w α}


variable {s₀ : Parents σ Q}

namespace Descendants

variable (l : Descendants s₀)


open Dilated

variable {p : 0 < κ} {j₁ j₂ : Duration κ} {B₀ : Set Chain} {f₁ : Duration κ → Family → ℝ}

variable {Y₁ : I → Book → ℝ}

def firstTime : I := ⟨0,le_rfl,by norm_num⟩

def extend (Y : I → Book → ℝ) (j : I) (z : Extended) := Y j z.1.1

def activated (p : 0 < κ) (Y : I → Book → ℝ) (j : Duration κ) (z : Extended) :=
  if endTime κ z.2.1.1 < j.val then extend Y (instantAt p j) z - extend Y firstTime z else 0

def onAsh (g : Extended → ℝ) : Chain → ℝ := Sum.elim (fun _ => 0) g

theorem extend_martingale (h : Martingale Y₁ available l.law) :
    Martingale (extend Y₁) (Tags.past Redrawn) l.joint :=
  let _ := l.thermal.finite
  let _ := l.markov
  Tags.martingale h

theorem activated_adapted (p : 0 < κ) (h : Martingale Y₁ available l.law) :
    StronglyAdapted (filtration p) (fun j => onAsh (activated p Y₁ j)) := by
  intro j
  have q : Measurable[Tags.past Redrawn (instantAt p j)] (Prod.snd : Extended → Redrawn) :=
    @measurable_snd _ _ (enlargedPast (instantAt p j)) _
  have v := (l.extend_martingale h).stronglyAdapted
  have m : firstTime ≤ instantAt p j := (instantAt p j).property.1
  have g : Measurable[Tags.past Redrawn (instantAt p j)] (activated p Y₁ j) :=
    Measurable.ite (measurableSet_lt ((endTime_meas _).comp q.fst.fst) measurable_const)
      ((v _).measurable.sub ((v firstTime).measurable.mono ((Tags.past Redrawn).mono m) le_rfl))
      measurable_const
  apply Measurable.stronglyMeasurable
  intro A a
  have c : Measurable[history WithNeutron p j] (fun _ : Family => (0:ℝ)) := measurable_const
  refine ⟨c a,g a,?_⟩
  intro z e
  change activated p Y₁ j z ∈ A ↔ 0 ∈ A
  rw [activated,ite_eq_right (not_lt.mpr e)]

theorem ash_test_integrable {g : Extended → ℝ} (h : Integrable g l.joint) :
    Integrable (onAsh g) l.events :=
  integrable_add_measure.mpr ⟨Timeline.left_embed.integrable_map_iff.mpr (integrable_zero _ _ _),
    Timeline.right_embed.integrable_map_iff.mpr h⟩

theorem ash_test {g : Extended → ℝ} (h : Integrable g l.joint) (m : MeasurableSet B₀) :
    (∫ z in B₀, onAsh g z ∂l.events) = ∫ z in Sum.inr ⁻¹' B₀, g z ∂l.joint := by
  unfold events
  rw [Measure.restrict_add,Measure.restrict_map measurable_inl m,Measure.restrict_map measurable_inr m]
  have i : Integrable (onAsh g) ((s₀.survivors.restrict (Sum.inl ⁻¹' B₀)).map Sum.inl) :=
    Timeline.left_embed.integrable_map_iff.mpr (integrable_zero _ _ _)
  have j : Integrable (onAsh g) ((l.joint.restrict (Sum.inr ⁻¹' B₀)).map Sum.inr) :=
    Timeline.right_embed.integrable_map_iff.mpr h.integrableOn
  rw [integral_add_measure i j,Timeline.left_embed.integral_map,Timeline.right_embed.integral_map]
  simp only [onAsh,Sum.elim_inl,Sum.elim_inr,integral_zero,zero_add]

end Descendants

end Genealogy
end Restart

end Kinetic.Joint
end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
