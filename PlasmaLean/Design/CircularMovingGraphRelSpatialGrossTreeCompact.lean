/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeDepth
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Compactness of the causal path code under uniform convergence on compact sets -/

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

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}

def velocityCap : ℝ≥0 := ⟨SI.light,light_pos.le⟩

def family (D : Set Space) :=
  {u : C(ℝ,Space) | (∀ t, u t ∈ closure D) ∧ LipschitzWith velocityCap u}

theorem family_compact (d : Regular D) : IsCompact (family D) := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · have e : ContinuousMap.toFun '' family D =
        (univ.pi fun _ : ℝ => closure D) ∩ {u | LipschitzWith velocityCap u} := by
      ext u
      constructor
      · rintro ⟨x,⟨a,b⟩,rfl⟩
        exact ⟨fun t _ => a t,b⟩
      intro k
      exact ⟨⟨u,k.2.continuous⟩,⟨fun t => k.1 t (mem_univ _),k.2⟩,rfl⟩
    rw [e]
    exact (isCompact_univ_pi (fun _ => d.bd.isCompact_closure)).inter_right
      (isClosed_setOfPred_lipschitzWith _)
  exact (LipschitzWith.uniformEquicontinuous _ velocityCap
    (fun u : family D => u.property.2)).equicontinuous

def allowed (D : Set Space) := {u : Code | Splice.causal D u}

theorem allowed_compact (d : Regular D) : IsCompact (allowed D) := by
  have h : IsCompact (univ : Set (↥token)) := isCompact_univ
  have e : IsCompact I := isCompact_Icc
  have b := h.prod (e.prod (e.prod (family_compact d)))
  apply b.of_isClosed_subset Splice.causal_closed
  intro u p
  have m := Splice.causal_iff.mp p
  exact ⟨mem_univ _,m.first,m.last,m.stays,Current.lipschitz m⟩

def bounded (D : Set Space) (C : ℝ≥0) :=
  {ν : FiniteMeasure Code | ν.mass ≤ C ∧ ν (allowed D)ᶜ = 0}

theorem bounded_compact (d : Regular D) (C : ℝ≥0) : IsCompact (bounded D C) :=
  isCompact_setOfPred_finiteMeasure_le_of_isCompact C (allowed_compact d)

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
