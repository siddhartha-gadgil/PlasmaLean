/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoTerms

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T R : ℝ} {χ H U J Q : ℝ → Y → ℝ} {K : Set Y} {ν : Y → ℝ}
    {V : ℝ → Y → Y} {C : ℝ → Fin 3 → Y → ℝ} {X : Y → ℝ}

def Comparison (T R : ℝ) (χ H U Q : ℝ → Y → ℝ) (ν : Y → ℝ)
    (V : ℝ → Y → Y) (C : ℝ → Fin 3 → Y → ℝ) (X : Y → ℝ) : Prop :=
  IntegrableOn (fun t => ∫ x, lhs R χ H U V t x) (Ioc 0 T) ∧
  IntegrableOn (fun t => ∫ x, rhs R χ H Q ν V C t x) (Ioc 0 T) ∧
  (∫ t in Ioc 0 T, ∫ x, lhs R χ H U V t x) ≤
    (∫ x, χ 0 x * phi R (X x-H 0 x)) + ∫ t in Ioc 0 T, ∫ x, rhs R χ H Q ν V C t x

theorem integrate (v : Confined T V) (h : ContDiff ℝ 1 (Function.uncurry H))
    (p : 0 < R) (u : Confined T U) (j : Confined T J) (c : Probe T K χ)
    (q : Confined T Q) (g : ∀ j, Confined T (fun t => C t j))
    (w : Continuous (fun x => (ν x)⁻¹)) (sx : Continuous X)
    (law : ∀ x ∈ K, Trace T (X x) (fun t => U t x) (fun t => J t x))
    (localLaw : ∀ t ∈ Icc 0 T,
      Integrable (fun x => χ t x * (n R (U t x-H t x) * (J t x-dt H t x))) →
      Integrable (rhs R χ H Q ν V C t) →
      (∫ x, χ t x * (n R (U t x-H t x) * (J t x-dt H t x))) ≤
        (∫ x, phi R (U t x-H t x) * acting χ V t x) + ∫ x, rhs R χ H Q ν V C t x) :
    Comparison T R χ H U Q ν V C X := by
  have a := (u.sub (confined h.continuous)).through (phi_one p).continuous
  have n₁ := (confined (dt_cont c.smooth)).mul a
  have n₂ := (confined c.smooth.continuous).mul
    (((u.sub (confined h.continuous)).through (n_one p).continuous).mul (j.sub (confined (dt_cont h))))
  have n₃ := a.mul (action v c.smooth)
  have b₁ := cl v h p u c
  have b₂ := cr v h R q c g w
  have l := (b₁.joint c.compact fun t _ x hx => by
    simp [lhs,acting,(c.zero t x hx).1,(c.zero t x hx).2]).integral_prod_left
  have o (t : ℝ) (x : Y) (hx : x ∉ K) : rhs R χ H Q ν V C t x = 0 := by
    simp [rhs,cost,c.off t x hx]
  have r := (b₂.joint c.compact fun t _ => o t).integral_prod_left
  obtain ⟨it,bt⟩ := initial c p h u j sx law
  refine ⟨l,r,?_⟩
  have b : (∫ t in Ioc 0 T, ∫ x, lhs R χ H U V t x) +
      (∫ t in Ioc 0 T, ∫ x, term R χ H U J t x) ≤
      ∫ t in Ioc 0 T, ∫ x, rhs R χ H Q ν V C t x := by
    simp only [Function.uncurry_apply_pair] at l r
    rw [← integral_add l it]
    apply integral_mono_ae (l.add it) r
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    have i₁ := n₁.slice_int c.compact ht' fun x hx => by simp [(c.zero t x hx).1]
    have i₂ := n₂.slice_int c.compact ht' fun x hx => by simp [c.off t x hx]
    have i₃ := n₃.slice_int c.compact ht' fun x hx => by simp [acting,(c.zero t x hx).2]
    have d := localLaw t ht' i₂ (b₂.slice_int c.compact ht' (o t))
    rw [Pi.add_apply]
    unfold lhs term
    simp_rw [mul_add (phi R _) (dt χ _ _),mul_comm (phi R _) (dt χ _ _)]
    erw [integral_neg,integral_add i₁ i₃,integral_add i₁ i₂]
    linarith only [d]
  linarith only [b,bt]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
