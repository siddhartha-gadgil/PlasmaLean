/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressFactor

/-! # The normal graph estimates expressed in the half-order Fourier norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- The height coordinates use the equivalent angular weight 1 + |m| + |n|.
The lower estimate has no multiplicative loss. -/
theorem norm_lower (i : CurvedFace) (f : Audit.Surface) (h : Heights)
    (r : ∀ k, h k = WallLinear.coefficients i f k) : i.loadHalf f ≤ ‖h‖^2 := by
  have t := lp.hasSum_norm (by norm_num : 0 < (2:ENNReal).toReal) h
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,r,coefficient_square] at t
  rw [WallL2.cost,← t.tsum_eq]
  exact ((half_iff.mp (summable_coeff h i r)).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_right (WallL2.weight_bound j) (sq_nonneg _)) t.summable)

variable (r : Normal u s) (k : Audit.Labels u s)

/-- Lift arbitrary, independently selected measured heights with a uniform norm
bound. One or both of the original states may vanish. -/
theorem norm_lift (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y z : s.V, ∃ a : s.V, k.f a = k.f y ∧ k.g a = k.g z ∧
      ‖a‖ ≤ M * ‖(r.h y,r.g z)‖ := by
  obtain ⟨L,hL,h⟩ := right_inverse_bound u s k pm pp pq pg hr hs
  refine ⟨√(L*2),Real.sqrt_nonneg _,fun y z => ?_⟩
  have h₁ j := (fourier u s r k y j).1
  have h₂ j := (fourier u s r k z j).2
  obtain ⟨a,f,g,b⟩ := h _ _ (summable_coeff _ _ h₁) (summable_coeff _ _ h₂)
  refine ⟨a,f,g,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  refine b.trans (mul_le_mul_of_nonneg_left ?_ hL)
  rw [two_mul]
  exact add_le_add
    ((norm_lower _ _ _ h₁).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (r.h y,r.g z)) 2))
    ((norm_lower _ _ _ h₂).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (r.h y,r.g z)) 2))

/-- The annihilator of the joint trace kernel has two order minus one-half
boundary components. -/
theorem two_faces (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    (L : s.V →L[ℝ] ℝ) (h : ∀ a, k.f a = 0 → k.g a = 0 → L a = 0) :
    ∃ Q R : Heights →L[ℝ] ℝ, ∀ y : s.V, L y = R (r.g y) - Q (r.h y) := by
  obtain ⟨M,_,m⟩ := norm_lift u s r k pm pp pq pg hr hs
  apply split r.h r.g L (C := ‖L‖ * M)
  intro y
  obtain ⟨a,f,g,b⟩ := m y y
  have e := h (a-y) (by rw [map_sub,f,sub_self]) (by rw [map_sub,g,sub_self])
  rw [map_sub] at e
  rw [← sub_eq_zero.mp e,mul_assoc]
  exact (L.le_opNorm a).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

/-- Factorization through the inner label alone. -/
theorem inner_face (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    (L : s.V →L[ℝ] ℝ) (h : ∀ a, k.f a = 0 → L a = 0) :
    ∃ P : Heights →L[ℝ] ℝ, ∀ y : s.V, P (r.h y) = L y := by
  obtain ⟨M,_,m⟩ := norm_lift u s r k pm pp pq pg hr hs
  suffices ∀ y, ‖L y‖ ≤ (‖L‖ * M) * ‖r.h y‖ by
    obtain ⟨P,_,p⟩ := factor _ _ this
    exact ⟨P,p⟩
  intro y
  obtain ⟨a,f,_,b⟩ := m y 0
  have e := h (a-y) (by rw [map_sub,f,sub_self])
  rw [map_sub] at e
  rw [← sub_eq_zero.mp e,mul_assoc]
  simp [Prod.norm_def] at b
  exact (L.le_opNorm a).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

/-- Factorization through the outer label alone. -/
theorem outer_face (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    (L : s.V →L[ℝ] ℝ) (h : ∀ a, k.g a = 0 → L a = 0) :
    ∃ P : Heights →L[ℝ] ℝ, ∀ y : s.V, P (r.g y) = L y := by
  obtain ⟨M,_,m⟩ := norm_lift u s r k pm pp pq pg hr hs
  suffices ∀ y, ‖L y‖ ≤ (‖L‖ * M) * ‖r.g y‖ by
    obtain ⟨P,_,p⟩ := factor _ _ this
    exact ⟨P,p⟩
  intro y
  obtain ⟨a,_,f,b⟩ := m 0 y
  have e := h (a-y) (by rw [map_sub,f,sub_self])
  rw [map_sub] at e
  rw [← sub_eq_zero.mp e,mul_assoc]
  simp [Prod.norm_def] at b
  exact (L.le_opNorm a).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
