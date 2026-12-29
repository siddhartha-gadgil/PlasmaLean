/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeBound

/-! # A local uniqueness theorem for symmetric first-order equations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior

namespace Cone

open TauCeti TauCeti.SymmetricHyperbolic

open Matrix Hyperbolic

variable {ι : Type} [Fintype ι]
    {M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ}
    {u : ℝ × Space → ι → ℝ}
    {z : ℝ × Space}

variable {S : Set (ℝ × Space)} {K : Set Space} {T δ L : ℝ}

/-- A local residual of at most first order in the amplitude of u
suffices. There is no smallness condition on the coefficients. -/
structure Relative (M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ)
    (u : ℝ × Space → ι → ℝ) (S : Set (ℝ × Space)) (δ L : ℝ) : Prop where
  positive : 0 < δ
  smooth : ∀ z ∈ S, ∀ a i j, ContDiffAt ℝ 2 (fun y => M a y i j) z
  field : ∀ z ∈ S, ContDiffAt ℝ 1 u z
  symm : ∀ z ∈ S, ∀ a, (M a z).IsSymm
  lower : ∀ z ∈ S, δ * ‖u z‖^2 ≤ u z ⬝ᵥ (M none z *ᵥ u z)
  upper : ∀ z ∈ S, ‖operator M u z‖ ≤ L * ‖u z‖

namespace Relative

theorem bound (h : Relative M u S δ L) (k : IsCompact S) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ S,
      ‖pair M z (u z) (operator M u z)‖ ≤ c * (u z ⬝ᵥ (M none z *ᵥ u z)) := by
  obtain ⟨C,p,b⟩ := pair_bound k h.smooth
  let l := max 1 L
  have a := h.positive
  refine ⟨C * l^2 / δ,by positivity,?_⟩
  intro z hz
  have q : ‖(u z,operator M u z)‖ ≤ l * ‖u z‖ := by
    rw [Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
      ((h.upper _ hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  calc
    _ ≤ C * ‖(u z,operator M u z)‖^2 := b _ hz _ _
    _ ≤ C * (l * ‖u z‖)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) q 2) p
    _ = C * l^2 / δ * (δ * ‖u z‖^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.lower z hz) (by positivity)

variable (h : Relative M u (Icc 0 T ×ˢ K) δ L)
include h

theorem estimate (k : IsCompact K) :
    ∃ c : ℝ, Estimate K (energy M u) (flux M u) T c c := by
  obtain ⟨c,p,b⟩ := h.bound (isCompact_Icc.prod k)
  have s (z) (hz : z ∈ Icc 0 T ×ˢ K) (a) (i j) :
      ContDiffAt ℝ 1 (fun y => M a y i j) z := (h.smooth _ hz a i j).of_le (by norm_num)
  refine ⟨c,p,fun t ht x hx => quadratic (s (t,x) ⟨ht,hx⟩)
    (h.field _ ⟨ht,hx⟩) none,?_,?_,?_,?_⟩
  · intro t ht x hx
    exact (flux_regular (s (t,x) ⟨ht,hx⟩) (h.field _ ⟨ht,hx⟩)).comp x
      (contDiffAt_const.prodMk contDiffAt_id)
  · intro t ht x hx
    exact (mul_nonneg h.positive.le (sq_nonneg _)).trans (h.lower (t,x) ⟨ht,hx⟩)
  · intro t ht x hx
    have g := b (t,x) ⟨ht,hx⟩
    rw [Prod.norm_def] at g
    exact (le_max_left _ _).trans g
  intro t ht x hx
  have g := b (t,x) ⟨ht,hx⟩
  rw [Prod.norm_def] at g
  rw [identity (s (t,x) ⟨ht,hx⟩) (h.field _ ⟨ht,hx⟩) (h.symm _ ⟨ht,hx⟩)]
  exact (le_abs_self _).trans ((le_max_right _ _).trans g)

/-- A single speed works for every initial ball contained in K. -/
theorem propagate (k : IsCompact K) :
    ∃ c ≥ (0:ℝ), ∀ {a : Space} {R : ℝ}, closedBall a R ⊆ K →
      (∀ y ∈ closedBall a R, u (0,y) = 0) →
      ∀ t ∈ Icc 0 T, ∀ x : Space, ‖x-a‖ + c*t < R → u (t,x) = 0 := by
  obtain ⟨c,e⟩ := h.estimate k
  refine ⟨c,e.speed,?_⟩
  intro a R sub zero t ht x hx
  have l : x ∈ K := by
    apply sub
    rw [mem_closedBall,dist_eq_norm]
    exact (le_add_of_nonneg_right (mul_nonneg e.speed ht.1)).trans hx.le
  have m : EqOn (energy M u 0) 0 (closedBall a R) := by
    intro y hy
    simp [energy,zero y hy]
  have q := e.propagate sub m ht hx
  by_contra ne
  exact ((mul_pos h.positive (sq_pos_of_pos (norm_pos_iff.mpr ne))).trans_le
    (h.lower (t,x) ⟨ht,l⟩)).ne' q

end Relative

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
