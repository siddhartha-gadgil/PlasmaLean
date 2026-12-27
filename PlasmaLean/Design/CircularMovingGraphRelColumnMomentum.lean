/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentumTail

/-! # Momentum support with local electric control -/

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

open RelJump

variable {q m : Fin 6 → ℝ} {T ρ P R t : ℝ} (pm : ∀ i, 0 < m i)
    (D H : Field) {g : ℝ → ℝ} {x₀ : Total} {f : ℝ → Total}

/-- Only the spatial cone reachable from the occupied launch region enters. -/
theorem local_momentum {F : ℝ → Total → Total} {K : ℝ≥0}
    (c : Continuous g) (b : localBoost q D R T g) (pr : 0 ≤ R)
    (hr : 0 ≤ ρ) (gain : Gain F K T) (l : Local F T) (loc : MomentumLocal P T F)
    (start : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 R → x₀ z = 0)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) ρ F x₀ T f) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (radius P g t) → f t z = 0 := by
  have inc (s) (hs : s ∈ Icc 0 T) : P ≤ radius P g s := by
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hs.1 ?_)
    intro a j
    exact (by positivity : 0 ≤ ‖q‖ * ‖D.val a 0‖).trans
      (b a ⟨j.1,j.2.trans hs.2⟩ 0 (mem_closedBall_self (add_nonneg pr j.1)))
  have space (s) (hs : s ∈ Icc 0 T) := l s hs 0 (R+s) (f s)
    (mild_support m q pm D H 0 R hr gain (fun v hv => l v hv _ _) start u hs).1
  exact MomentumCut.local_tail m q pm D H P R c b hr gain
    (fun s hs => MomentumCut.tail_lip 0 _ (gain.lip s hs)
      (loc s hs _ (inc s hs))) start space off u ht

/-- Local electric work bound for an actual reactive and scattering source. -/
theorem momentum {M N δ : ℝ} {G : ℝ → Cell → Cell} (a : Source q T ρ M N P G)
    {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i)) (pd : 0 < δ)
    (pr : 0 ≤ R) (c : Continuous g)
    (b : ∀ s ∈ Icc 0 T, ∀ x ∈ closedBall (0:Space) (R+T), ‖q‖ * ‖D.val s x‖ ≤ g s)
    (start : ∀ᵐ z ∂ν, z.1 ∉ closedBall 0 R → x₀ z = 0)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0)
    (u : Solves (transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (P + ∫ s in (0:ℝ)..t, g s) → f t z = 0 :=
  local_momentum pm D H c
    (fun s hs x hx => b s hs x (closedBall_subset_closedBall (add_le_add_right hs.2 R) hx))
    pr (a.bounded h pd).loss (gain a h δ) (a.local_gain h δ) (a.momentum h δ)
    start off u ht

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
