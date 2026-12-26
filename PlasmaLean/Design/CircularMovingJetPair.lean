/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPulledShape

/-! # Weighted derivative estimates for inverse metric pairings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

open MeasureTheory
open scoped RealInnerProductSpace

/-- Uniform bounds on all time derivatives of a family of curves at zero.
Each derivative order has its own constant, with the same weight on the indices. -/
structure JetBound {ι H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (w : ι → ℝ) (F : ι → ℝ → H) : Prop where
  smooth : ∀ i, ContDiffAt ℝ ∞ (F i) 0
  bound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖iteratedDeriv n (F i) 0‖ ≤ C * w i

namespace JetBound
variable {ι κ : Type*} {w v : ι → ℝ}

section
variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : ι → ℝ → H}

/-- A difference of two controlled load families is controlled. -/
theorem sub (f : JetBound w F) (g : JetBound w G) :
    JetBound w (fun i t => F i t - G i t) := by
  refine ⟨fun i => (f.smooth i).sub (g.smooth i),?_⟩
  intro n
  obtain ⟨A,pa,fa⟩ := f.bound n
  obtain ⟨B,pb,gb⟩ := g.bound n
  refine ⟨A+B,add_nonneg pa pb,fun i => ?_⟩
  rw [iteratedDeriv_fun_sub ((f.smooth i).of_le (by simp)) ((g.smooth i).of_le (by simp)),
    add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (fa i) (gb i))

/-- Reversing the boundary orientation preserves all bounds. -/
theorem neg (f : JetBound w F) : JetBound w (fun i t => -F i t) := by
  refine ⟨fun i => (f.smooth i).neg,?_⟩
  intro n
  obtain ⟨C,pc,b⟩ := f.bound n
  exact ⟨C,pc,fun i => by rw [iteratedDeriv_fun_neg,norm_neg]; exact b i⟩

/-- A derivative shifts the order required in the original estimate. -/
theorem derivative (f : JetBound w F) : JetBound w (fun i => deriv (F i)) := by
  refine ⟨fun i => (f.smooth i).derivWithin (by simp),?_⟩
  intro n
  simpa only [iteratedDeriv_succ'] using f.bound (n+1)

/-- Reindexing transports the weight. -/
theorem reindex (f : JetBound w F) (p : κ → ι) :
    JetBound (fun j => w (p j)) (fun j => F (p j)) := by
  refine ⟨fun j => f.smooth (p j),?_⟩
  intro n
  obtain ⟨C,pc,b⟩ := f.bound n
  exact ⟨C,pc,fun j => b (p j)⟩

/-- Leibniz estimate for the evaluation of a varying bounded operator. -/
theorem apply {L : ι → ℝ → H →L[ℝ] E} (l : JetBound v L) (f : JetBound w F)
    (pv : ∀ i, 0 ≤ v i) :
    JetBound (fun i => v i * w i) (fun i t => L i t (F i t)) := by
  refine ⟨fun i => (l.smooth i).clm_apply (f.smooth i),?_⟩
  intro n
  induction n generalizing L F with
  | zero =>
    obtain ⟨A,pa,la⟩ := l.bound 0
    obtain ⟨B,pb,fb⟩ := f.bound 0
    refine ⟨A*B,mul_nonneg pa pb,fun i => ?_⟩
    simp only [iteratedDeriv_zero] at la fb ⊢
    rw [mul_mul_mul_comm]
    exact ((L i 0).le_opNorm _).trans
      (mul_le_mul (la i) (fb i) (norm_nonneg _) (mul_nonneg pa (pv i)))
  | succ n ih =>
    obtain ⟨A,pa,la⟩ := ih l.derivative f
    obtain ⟨B,pb,fb⟩ := ih l f.derivative
    refine ⟨A+B,add_nonneg pa pb,fun i => ?_⟩
    have eq : deriv (fun t => L i t (F i t)) =ᶠ[𝓝 (0:ℝ)]
        (fun t => deriv (L i) t (F i t) + L i t (deriv (F i) t)) := by
      have cl : ContDiffAt ℝ 1 (L i) 0 := (l.smooth i).of_le (by simp)
      have cf : ContDiffAt ℝ 1 (F i) 0 := (f.smooth i).of_le (by simp)
      filter_upwards [cl.eventually (by simp),cf.eventually (by simp)] with t ct dt
      exact ((ct.differentiableAt one_ne_zero).hasDerivAt.clm_apply
        (dt.differentiableAt one_ne_zero).hasDerivAt).deriv
    have a := (l.derivative.smooth i).clm_apply (f.smooth i)
    have b := (l.smooth i).clm_apply (f.derivative.smooth i)
    rw [iteratedDeriv_succ',eq.iteratedDeriv_eq n,iteratedDeriv_fun_add
      (a.of_le (by simp)) (b.of_le (by simp)),add_mul]
    exact (norm_add_le _ _).trans (add_le_add (la i) (fb i))

/-- Applying a single smooth operator curve does not change the weight. -/
theorem action (f : JetBound w F) {L : ℝ → H →L[ℝ] E} (c : ContDiffAt ℝ ∞ L 0) :
    JetBound w (fun i t => L t (F i t)) := by
  have l : JetBound (fun _ : ι => 1) (fun _ => L) := by
    refine ⟨fun _ => c,fun n => ⟨‖iteratedDeriv n L 0‖,norm_nonneg _,fun i => ?_⟩⟩
    rw [mul_one]
  simpa only [one_mul] using l.apply f (fun _ => zero_le_one)

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : ι → ℝ → H} {A : ℝ → H →L[ℝ] H}

/-- The inverse metric pairing is smooth in time near the reference metric. -/
theorem pair_smooth (f : JetBound w F) (ca : ContDiffAt ℝ ∞ A 0) (ia : (A 0).IsInvertible)
    (i j : ι) : ContDiffAt ℝ ∞ (fun t => ⟪F i t,(A t).inverse (F j t)⟫) 0 :=
  (f.smooth i).inner ℝ (((ia.contDiffAt_map_inverse (n := ∞)).comp 0 ca).clm_apply
    (f.smooth j))

/-- Uniform derivative bounds on the inverse metric pairing retain exactly one
weight for each input, independently of the derivative order. -/
theorem pair_bound (f : JetBound w F) (pw : ∀ i, 0 ≤ w i)
    (ca : ContDiffAt ℝ ∞ A 0) (ia : (A 0).IsInvertible) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j,
      |iteratedDeriv n (fun t => ⟪F i t,(A t).inverse (F j t)⟫) 0| ≤ C * (w i * w j) := by
  have l := (f.reindex (@Prod.fst ι ι)).action (contDiffAt_const (c := innerSL ℝ (E := H)))
  have r := (f.reindex (@Prod.snd ι ι)).action
    (L := fun t => (A t).inverse) ((ia.contDiffAt_map_inverse (n := ∞)).comp 0 ca)
  obtain ⟨C,pc,b⟩ := (l.apply r (fun i => pw i.1)).bound n
  exact ⟨C,pc,fun i j => b (i,j)⟩

end JetBound
end PlasmaLean.Circular.Construction.Flow.Persist
