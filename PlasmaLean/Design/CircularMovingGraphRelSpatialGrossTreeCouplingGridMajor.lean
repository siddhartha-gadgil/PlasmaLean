/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingGridLoss

/-! # One integrable bound for a measured observable over the full pulse -/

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
variable {w : Book → ℝ} {C : ℝ}

namespace Ledger
variable (p : Ledger D y i univ P Q)
include p

/-- The bound can be chosen independently of the starting observation.
The potentially singular angular generator enters only through its
known integrability and that of the squared observable's generator. -/
theorem square_major (j : u ∈ tests y i) :
    ∃ q : Marked → ℝ, Integrable q Q ∧ (∀ z, 0 ≤ q z) ∧
      ∀ᵐ z ∂Q, ∀ a, squareRate y i u (z.1 a) z.2 ≤ q z := by
  obtain ⟨C,k⟩ := (compact p.regular y i 0 10).exists_bound_of_continuousOn
    (p.regularity j).1.continuousOn
  let v := Transition.Jet.product (frequency y i) u u
  let q : Marked → ℝ := fun z => ‖v.2.1 z.2‖ + (2 * |C|) * ‖u.2.1 z.2‖
  have e : v ∈ tests y i := (closed y i).mul _ j _ j
  refine ⟨q,(p.drift_int e).norm.add ((p.drift_int j).norm.const_mul _),
    fun z => add_nonneg (norm_nonneg _) (by positivity),?_⟩
  filter_upwards [p.lift p.inside] with z h
  intro a
  have r : squareRate y i u (z.1 a) z.2 =
      v.2.1 z.2 - (2 * u.1 (z.1 a)) * u.2.1 z.2 := by
    unfold squareRate v Transition.Jet.product
    dsimp
    ring
  rw [r]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_sub_le _ _).trans
  apply add_le_add le_rfl
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((k _ (h a)).trans (le_abs_self _)) (by norm_num)) (norm_nonneg _)

/-- The same finite density controls both endpoint and marked mean-square
errors. On a partition, the second bound sums to at most the mesh size
times the integral over the whole pulse. -/
theorem square_estimate (j : u ∈ tests y i) :
    ∃ q : Marked → ℝ, Integrable q Q ∧ (∀ z, 0 ≤ q z) ∧
      ∀ a b : Stamp, a ≤ b →
        ((∫ z, (u.1 (z b) - u.1 (z a))^2 ∂P) ≤
          ∫ z in during (instant a) (instant b), q z ∂Q) ∧
        ((∫ z in during (instant a) (instant b), (u.1 z.2 - u.1 (z.1 a))^2 ∂Q) ≤
          (instant b - instant a) * ∫ z in during (instant a) (instant b), q z ∂Q) := by
  obtain ⟨q,m,n,v⟩ := p.square_major j
  refine ⟨q,m,n,fun a b h => ?_⟩
  have l := v.mono fun _ k => k a
  have k (x : State) : (u.1 x - u.1 x)^2 = 0 := by simp
  exact ⟨(p.square j).endpoint_bound h k m l,
    (p.square j).occupation_bound h k (fun _ _ => sq_nonneg _)
      (p.pairs _ (mem_univ _) _ (mem_univ _) h) m (ae_of_all _ n) l⟩

end Ledger

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
