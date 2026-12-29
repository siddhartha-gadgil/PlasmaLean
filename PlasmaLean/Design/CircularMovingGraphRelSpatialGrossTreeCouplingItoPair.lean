/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoGain

/-! # Bilinear isometry for elementary angular stochastic gains -/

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

structure GainPair (P : Measure Book) (Q : Measure Marked) (v w : I) (X Y : Book → ℝ)
    (A B : Fin 3 → Marked → ℝ) : Prop where
  left : MemLp X 2 P
  right : MemLp Y 2 P
  integrable : Integrable (pairAmp A B) Q
  value : (∫ z, (X*Y) z ∂P) = ∫ z in during v.val w.val, pairAmp A B z ∂Q

theorem GainPair.flip (k : GainPair P Q v w X Y A B) : GainPair P Q v w Y X B A := by
  have e : pairAmp B A = pairAmp A B := by
    ext z
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨k.right,k.left,e ▸ k.integrable,?_⟩
  rw [mul_comm,e,k.value]

theorem GainPair.add {C : Fin 3 → Marked → ℝ}
    (a : GainPair P Q v w X Y A B) (b : GainPair P Q v w f Y C B) :
    GainPair P Q v w (X+f) Y (A+C) B := by
  have e : pairAmp (A+C) B = pairAmp A B + pairAmp C B := by
    ext z
    simp [pairAmp,add_mul,Finset.sum_add_distrib]
  refine ⟨a.left.add b.left,a.right,e ▸ a.integrable.add b.integrable,?_⟩
  rw [add_mul,e]
  simp only [Pi.add_apply]
  rw [integral_add (a.left.integrable_mul a.right) (b.left.integrable_mul b.right),
    integral_add a.integrable.integrableOn b.integrable.integrableOn,a.value,b.value]

theorem Ledger.gain_pair (p : Ledger D y i univ P Q)
    (b : ∀ q : Space, 0 ≤ y.ν i ‖q‖) (q : v ≤ w)
    (a : LocalGain y i P v w X A) (d : LocalGain y i P v w Y B) :
    GainPair P Q v w X Y A B := by
  have := p.finite
  induction a with
  | add _ _ h k => exact h.add k
  | @weighted u f j e =>
    induction d with
    | add _ _ h k => exact (h.flip.add k.flip).flip
    | @weighted u' h k l =>
      refine ⟨e.two (p.increment_two j v w),l.two (p.increment_two k v w),?_,?_⟩
      · rw [weighted_cov b]
        exact p.weighted_int j k (e.mul l)
      rw [mul_mul_mul_comm,weighted_cov b]
      exact p.weighted_moment j k q (e.mul l)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
