/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoPair

/-! # Itô isometry for concatenated kinetic martingale gains -/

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
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}

/-- Cumulative gain at the current time, with a prescribed angular
energy density on the marked occupation measure. -/
structure Accumulated (P : Measure Book) (Q : Measure Marked) (v : I)
    (X : Book → ℝ) (A : Fin 3 → Marked → ℝ) : Prop where
  adapted : StronglyMeasurable[available v] X
  square : MemLp X 2 P
  isometry : (∫ z, X z ^ 2 ∂P) = ∫ z in during 0 v.val, pairAmp A A z ∂Q

theorem Accumulated.start (P : Measure Book) (Q : Measure Marked) (A : Fin 3 → Marked → ℝ) :
    Accumulated P Q clockZero 0 A := by
  refine ⟨stronglyMeasurable_const,MemLp.zero,?_⟩
  simp [clockZero,during]

theorem Ledger.accumulate (p : Ledger D y i univ P Q)
    (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) (q : v ≤ w)
    (a : Accumulated P Q v X A) (d : LocalGain y i P v w Y B)
    (m : Integrable (pairAmp A A) Q)
    (e : ∀ z ∈ during v.val w.val, ∀ l, B l z = A l z) :
    Accumulated P Q w (X+Y) A := by
  have r := p.gain_pair b q d d
  refine ⟨(a.adapted.mono (available.mono q)).add (p.local_observed q d),
    a.square.add r.left,?_⟩
  have k : (∫ z in during v.val w.val, pairAmp B B z ∂Q) =
      ∫ z in during v.val w.val, pairAmp A A z ∂Q := by
    apply setIntegral_congr_fun (measurable_during _ _)
    exact fun z t => Finset.sum_congr rfl fun _ _ => congrArg₂ (· * ·) (e z t _) (e z t _)
  have l := p.local_orthogonal q d a.adapted a.square
  have u := (a.square.integrable_mul r.left).const_mul 2
  have g : (fun z => (X+Y) z ^ 2) =
      (fun z => X z ^ 2 + 2 * (X*Y) z + (Y*Y) z) := by
    ext z
    simp only [Pi.add_apply,Pi.mul_apply]
    ring
  rw [g,integral_add (a.square.integrable_sq.fun_add u) (r.left.integrable_mul r.left),
    integral_add a.square.integrable_sq u,integral_const_mul,r.value,k,a.isometry,
    during_add m v.property.1 q]
  simp only [Pi.mul_apply,l,mul_zero,add_zero]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
