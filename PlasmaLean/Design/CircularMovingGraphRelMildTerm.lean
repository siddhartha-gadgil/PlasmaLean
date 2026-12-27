/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildPulse

/-! # Adding conservative loss-shifted local source terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


/-- Estimates on a local source term that are stable under finite sums.
The bound on the selected fuel components has no additive growth. -/
structure SourceTerm (q : Fin 6 → ℝ) (ρ N P : ℝ) (G : ℝ → Cell → Cell) where
  K : ℝ≥0
  joint : Continuous (fun z : ℝ × Cell => G z.1 z.2)
  lip : ∀ t, LipschitzWith K (G t)
  zero : ∀ t, G t 0 = 0
  shift : 0 ≤ ρ
  growth : 0 ≤ N
  box : ∀ t, ∀ {M u}, Box M u → Box (ρ*M+N) (G t u)
  fuel : ∀ t u, ∀ᵐ y ∂Species.μ, y.1 ∈ fuels → G t u y ≤ ρ*u y
  charged : ∀ t u, (∫ y, G t u y * q y.1 ∂Species.μ) = ρ * ∫ y, u y * q y.1 ∂Species.μ
  reach : ∀ t, ∀ r ≥ P, ∀ u : Cell,
    (∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 r → u y = 0) →
    ∀ᵐ y ∂Species.μ, y.2 ∉ closedBall 0 r → G t u y = 0

variable {q : Fin 6 → ℝ} {ρ μ N L P R : ℝ} {F G : ℝ → Cell → Cell}

theorem weighted (q : Fin 6 → ℝ) (x : Cell) :
    Integrable (fun y => x y * q y.1) Species.μ := by
  have i := L1.integrable_coeFn x
  refine (i.norm.mul_const ‖q‖).mono' (i.aestronglyMeasurable.mul
    (((continuous_of_discreteTopology : Continuous q).comp continuous_fst).aestronglyMeasurable)) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)

namespace SourceTerm

def add (a : SourceTerm q ρ N P F) (b : SourceTerm q μ L R G) :
    SourceTerm q (ρ+μ) (N+L) (max P R) (fun t u => F t u + G t u) where
  K := a.K + b.K
  joint := a.joint.add b.joint
  lip t := (a.lip t).add (b.lip t)
  zero t := by rw [a.zero,b.zero,add_zero]
  shift := add_nonneg a.shift b.shift
  growth := add_nonneg a.growth b.growth
  box t := by
    intro M u h
    rw [add_mul,add_add_add_comm]
    exact (a.box t h).add (b.box t h)
  fuel t u := by
    filter_upwards [a.fuel t u,b.fuel t u,Lp.coeFn_add (F t u) (G t u)] with z m n w h
    rw [w,Pi.add_apply,add_mul]
    exact add_le_add (m h) (n h)
  charged t u := by
    rw [add_mul,← a.charged t u,← b.charged t u,← integral_add
      (weighted q (F t u)) (weighted q (G t u))]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (F t u) (G t u)] with y h
    rw [h,Pi.add_apply,add_mul]
  reach t r hr u h := by
    filter_upwards [a.reach t r ((le_max_left _ _).trans hr) u h,
      b.reach t r ((le_max_right _ _).trans hr) u h,Lp.coeFn_add (F t u) (G t u)] with z i j e w
    rw [e,Pi.add_apply,i w,j w,add_zero]

def source (a : SourceTerm q ρ N P F) {M : ℝ} (h : 0 < M) (T : ℝ) {P' : ℝ}
    (p : P ≤ P') : Source q T ρ M N P' F where
  K := a.K
  joint := a.joint
  lip := a.lip
  zero := a.zero
  safe := ⟨h,a.growth,a.shift,a.joint.continuousOn,fun t _ =>
    (a.lip t).lipschitzOnWith,fun t _ _ h => a.box t h⟩
  consumes := by
    intro t _ u b g
    filter_upwards [a.box t b,a.fuel t u,g] with y d e i j
    exact ⟨d.1,(e j).trans (mul_le_mul_of_nonneg_left (i j).2 a.shift)⟩
  charged t _ x _ := a.charged t x
  reach t _ r hr := a.reach t r (p.trans hr)

end SourceTerm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
