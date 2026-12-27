/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnLaunch

/-! # Normal support by comparison with two expanding balls -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

variable {n v : Space} {Z R t : ℝ}

theorem enclose (pv : ‖v‖ = 1) (pz : 0 ≤ Z) {x : Space}
    (hx : x ∈ closedBall (0:Space) R) (h : ⟪x,v⟫ ≤ Z) :
    x ∈ closedBall ((-(R^2)) • v) (R^2+Z+1) := by
  rw [mem_closedBall,dist_eq_norm]
  rw [mem_closedBall_zero_iff] at hx
  have k : ‖x‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) hx _
  have i := norm_sub_sq_real x ((-(R^2)) • v)
  rw [real_inner_smul_right,norm_smul,pv,mul_one,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (sq_nonneg R)] at i
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg R),sq_nonneg (Z+1)]

theorem inside (pv : ‖v‖ = 1) {x : Space}
    (hx : x ∈ closedBall ((-(R^2)) • v) (R^2+Z+1+t)) : ⟪x,v⟫ ≤ Z+1+t := by
  rw [mem_closedBall,dist_eq_norm] at hx
  have c := real_inner_le_norm (x-(-(R^2)) • v) v
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,pv,mul_one] at c
  linarith


variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {T ρ M N P δ W h b : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : 0 ≤ T} {k : MaxwellGroup.Kernel} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

variable (pd : 0 < δ)
    (r : Model m q pm k p D n W (ρ+δ⁻¹) M N P R (a.gain hr δ) x₀ u₀ u f)

include r in
theorem Model.extended :
    Solves (flights m q pm k p D 1 u) (ρ+δ⁻¹) (extendGain p M N (a.gain hr δ)) x₀ T f := by
  refine ⟨r.equation.cont,?_⟩
  intro t ht
  rw [r.equation.equation t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  have j := uIcc_subset_Icc ⟨le_rfl,p⟩ ht hs
  rw [extend_eq p j,(r.box s j).fix]

include pd r

theorem Model.half (off : ∀ᵐ z ∂ν, z.1 ∉ band n R Z → x₀ z = 0)
    (pz : 0 ≤ Z) (pv : ‖v‖ = 1) (e : ∀ x ∈ band n R Z, ⟪x,v⟫ ≤ Z)
    (ht : t ∈ Icc 0 T) :
    (∀ᵐ z ∂ν, Z+1+t < ⟪z.1,v⟫ → f t z = 0) ∧
    ∀ᵐ x, Z+1+t < ⟪x,v⟫ → current m q pm (f t) x = 0 := by
  have b' := a.bounded hr pd
  obtain ⟨s,d⟩ := mild_support m q pm (E k p u) (B k p D u) ((-(R^2)) • v) (R^2+Z+1)
    b'.loss (b'.extend p) (fun w hw => (a.local_gain hr δ).extend p M N w hw _ _)
    (off.mono fun z l j => l fun j' => j (enclose pv pz j'.1 (e _ j'))) r.extended ht
  exact ⟨s.mono fun _ a' h' => a' fun l => h'.not_ge (inside pv l),
    d.mono fun _ a' h' => a' fun l => h'.not_ge (inside pv l)⟩

theorem Model.normal (off : ∀ᵐ z ∂ν, z.1 ∉ band n R Z → x₀ z = 0)
    (pz : 0 ≤ Z) (pn : ‖n‖ = 1) (ht : t ∈ Icc 0 T) :
    (∀ᵐ z ∂ν, Z+1+t < |⟪z.1,n⟫| → f t z = 0) ∧
    ∀ᵐ x, Z+1+t < |⟪x,n⟫| → current m q pm (f t) x = 0 := by
  have i := r.half pd off pz pn (fun _ e => (le_abs_self _).trans e.2) ht
  have j := r.half pd off pz ((norm_neg n).trans pn) (fun x e => by
    rw [inner_neg_right]
    exact (neg_le_abs _).trans e.2) ht
  constructor
  · filter_upwards [i.1,j.1] with z l m' e
    rw [inner_neg_right] at m'
    exact (lt_abs.mp e).elim l m'
  · filter_upwards [i.2,j.2] with x l m' e
    rw [inner_neg_right] at m'
    exact (lt_abs.mp e).elim l m'

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
