/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoAtom

/-! # Elementary stochastic gains on one time interval -/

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

/-- A finite combination of kinetic martingale increments, multiplied
by weights known at the left endpoint. The second component records
the corresponding combination of angular amplitudes. -/
inductive LocalGain (y : SI.System W) (i : Fin 4) (P : Measure Book) (v w : I) :
    (Book → ℝ) → (Fin 3 → Marked → ℝ) → Prop where
  | weighted {u : Transition.Jet State} {f : Book → ℝ} (j : u ∈ tests y i) (a : PastWeight P v f) :
      LocalGain y i P v w (f * increment u v w) (weightedAmp y i u f)
  | add {X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ} (a : LocalGain y i P v w X A) (b : LocalGain y i P v w Y B) :
      LocalGain y i P v w (X + Y) (A + B)

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

theorem local_two (a : LocalGain y i P v w X A) : MemLp X 2 P := by
  have := p.finite
  induction a with
  | weighted j a => exact a.two (p.increment_two j v w)
  | add _ _ h k => exact h.add k

theorem local_observed (q : v ≤ w) (a : LocalGain y i P v w X A) :
    StronglyMeasurable[available w] X := by
  induction a with
  | weighted j a =>
    have m := (p.real_martingale j).stronglyAdapted
    exact (a.adapted.mono (available.mono q)).mul ((m w).sub ((m v).mono (available.mono q)))
  | add _ _ h k => exact h.add k

theorem local_centered (q : v ≤ w) (a : LocalGain y i P v w X A) :
    P[X|available v] =ᵐ[P] 0 := by
  have := p.finite
  induction a with
  | weighted j a =>
    have h := (p.increment_two j v w).integrable (by norm_num)
    apply (condExp_mul_of_stronglyMeasurable_left a.adapted (a.integrable h) h).trans
    exact (EventuallyEq.rfl.mul (p.increment_centered j q)).trans (by rw [mul_zero])
  | add a b h k =>
    apply (condExp_add ((p.local_two a).integrable (by norm_num))
      ((p.local_two b).integrable (by norm_num)) (available v)).trans
    exact (h.add k).trans (by rw [add_zero])

theorem local_orthogonal (q : v ≤ w) (a : LocalGain y i P v w X A)
    (m : StronglyMeasurable[available v] f) (k : MemLp f 2 P) :
    ∫ z, f z * X z ∂P = 0 := by
  have := p.finite
  have d := p.local_two a
  change (∫ z, (f * X) z ∂P) = 0
  rw [← integral_condExp (f:=f * X) (available.le v)]
  have e := condExp_mul_of_stronglyMeasurable_left m (k.integrable_mul d)
    (d.integrable (by norm_num))
  rw [integral_congr_ae (e.trans (EventuallyEq.rfl.mul (p.local_centered q a))),mul_zero]
  exact integral_zero ..

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
