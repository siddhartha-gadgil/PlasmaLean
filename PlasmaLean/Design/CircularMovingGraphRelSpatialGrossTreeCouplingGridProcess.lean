/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridFrozen

/-! # A continuous phase law with lifetimes and the measured kinetic generator -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

/-- The measured signed-source transport is realized by a finite law of
continuous laboratory-frame trajectories. The first and last coordinates
record creation and removal phases. The observable martingale has an
adapted version simultaneously equal to its time-integral expression
on almost every history for each specified test. -/
structure Process (D : Set Space) (y : SI.System W) (i : Fin 4) (P : Measure Book) : Prop where
  finite : IsFiniteMeasure P
  adapted : StronglyAdapted available (fun t z => travel z t.val)
  entries : P.map (fun z => z first) =
    sample D y i 0 + weight (box D y i 0 10) (signed y i)
  removals : P.map (fun z => z last) =
    sample D y i 10 + weight (box D y i 0 10) (-signed y i)
  snapshot : ∀ t ∈ I, P.map (fun z => travel z t) = Kinetic.snapshot D y i t
  active : ∀ t ∈ I, (P.restrict {z | t ∈ Icc (z first).1 (z last).1}).map
    (fun z => travel z t) = sample D y i t
  histories : ∀ᵐ z ∂P,
    ContinuousOn (travel z) I ∧ (∀ a, travel z (instant a) = z a) ∧
    (z first).1 ≤ (z last).1 ∧
    (∀ t ∈ Icc (0:ℝ) (z first).1, travel z t = z first) ∧
    (∀ t ∈ Icc (z last).1 10, travel z t = z last) ∧
    (∀ t ∈ I, travel z t ∈ chamber D y i 0 10) ∧
    (∀ r ∈ I, ∀ s ∈ I, r ≤ s → feasible r s (travel z r) (travel z s)) ∧
    ∀ t ∈ I, (travel z t).1 = max (z first).1 (min t (z last).1)
  integrable : ∀ g : State → ℝ, Measurable g → Integrable g (occupied D y i 0 10) →
    (∀ᵐ z ∂P, IntegrableOn (fun t => g (travel z t)) (lived z)) ∧
      Integrable (fun z => ∫ t in lived z, ‖g (travel z t)‖) P
  equation : ∀ u ∈ tests y i, Martingale (realCorrected u) available P ∧
    ∀ᵐ z ∂P, (∀ v : I, realCorrected u v z = compensatedAt u v.val z) ∧
      Continuous (fun v : I => realCorrected u v z)

/-- Suppress the auxiliary marked law from the final realization. -/
theorem Ledger.process (p : Ledger D y i univ P Q) (r : KineticBalance D y i R) :
    Process D y i P := by
  refine ⟨p.finite,travel_adapted,p.entries,p.removals,fun _ => p.real_snapshot r,
    fun _ => p.alive_sample r,?_,fun _ => p.path_int,
    fun _ j => ⟨p.real_martingale j,p.real_value j⟩⟩
  filter_upwards [p.continuous_paths,p.ordered,p.frozen,p.real_support] with z e m h l
  exact ⟨e.1,e.2,(m _ _ (first_le last)).1.1,h.1,h.2,l⟩

/-- Starting from the actual SI weak balance yields the full continuous martingale law. -/
theorem process (d : Regular D) (r : KineticBalance D y i R)
    (b : ∀ v : Space, 0 ≤ y.ν i ‖v‖) : ∃ P, Process D y i P := by
  obtain ⟨P,_,p⟩ := dense_ledger d r b
  exact ⟨P,p.process r⟩

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
