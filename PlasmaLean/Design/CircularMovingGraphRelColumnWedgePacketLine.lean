/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketReorder

/-! # Tangent domination by the local smoothed-gradient demand -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {R C ε h : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Domain → ℝ}
variable {a : ℝ} {V : Fin 6 → ℝ → ℝ}
  {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ}

def maxCharge (e : ℝ) := ∑ i, |charges e i|

theorem maxCharge_nonneg (e : ℝ) : 0 ≤ maxCharge e :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem charge_le (e : ℝ) (i : Fin 6) : |charges e i| ≤ maxCharge e :=
  Finset.single_le_sum (fun j _ => abs_nonneg (charges e j)) (Finset.mem_univ i)

def lineCost (r : Realization T e M P D Z L d par angle H l r₀) (f : Cone.Box)
    (V : Fin 6 → ℝ → ℝ) (θ : ℝ → ℝ) (a h t : ℝ) (y : Y) (x : Cone.Tangent) :=
  if |y.1| ≤ T+2 then
    maxCharge e * θ t * (Cone.beta x * f.val t y.1 x) * Variation.unweightedLine r V (a*h) h t y
  else 0

theorem lineCost_integral (r : Realization T e M P D Z L d par angle H l r₀)
    (f : Cone.Box) (V : Fin 6 → ℝ → ℝ) (θ : ℝ → ℝ) (a h t : ℝ) (y : Y) :
    Integrable (lineCost r f V θ a h t y) ∧
      (∫ x, lineCost r f V θ a h t y x) =
        maxCharge e * θ t * Cone.demand r f V (T+2) (a*h) h t y := by
  unfold lineCost
  by_cases g : |y.1| ≤ T + 2
  · have j := (((f.integ t y.1).const_mul (maxCharge e * θ t)).mul_const
      (Variation.unweightedLine r V (a*h) h t y))
    simp only [g,ite_true,Cone.demand]
    refine ⟨j,?_⟩
    rw [integral_mul_const,integral_const_mul,mul_assoc]
    rfl
  · simp [g,Cone.demand]

theorem lineCost_bound (r : Realization T e M P D Z L d par angle H l r₀)
    (f : Cone.Box) (K : Set Space) (B : ℝ) (w : ∀ i, Variation.Weight ε (V i))
    (j : 0 < a) (l : 0 < h)
    (u : TimeTest T θ ξ) (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (t : ℝ) (y : Y) (x : Cone.Tangent) :
    (∑ i, restrictSlot K (fun z => gradientSlot r f V B a h (tube θ ρ χ) i (t,z)) (y,x)) ≤
      lineCost r f V θ a h t y x := by
  by_cases g : |y.1| ≤ T + 2
  · rw [lineCost,ite_eq_left g,Variation.unweightedLine,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have p := weight_pos w i y.2
    have n := u.nonneg t
    have b : 0 ≤ Cone.beta x := (exp_pos _).le
    have d := f.nonneg t y.1 x
    have h₁ := maxCharge_nonneg e
    have v : 0 ≤ maxCharge e * θ t * (Cone.beta x * f.val t y.1 x) *
        (V i ‖y.2‖ * ‖Variation.productGrad (a*h) h (speciesPhase r i t) y‖) := by positivity
    rw [restrictSlot_value,ite_eq_right (mul_pos j l).ne']
    split
    · change gradientSlot r f V B a h (tube θ ρ χ) i (t,stack x y.1,y.2) ≤ _
      unfold gradientSlot
      split
      · have e₁ : spatial ρ χ (stack x y.1) ≤ Cone.beta x := by
          simpa only [lateral_stack] using (spatial_bound c k (stack x y.1)).2
        change tube θ ρ χ (t,stack x y.1) * V i ‖y.2‖ * |charges e i| *
          gap f (t,stack x y.1) * ‖Variation.productGrad (a*h) h (speciesPhase r i t) y‖ ≤ _
        rw [gap_stack,tube]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e₁ n) p)
            (charge_le e i) (abs_nonneg _) (by positivity)) d) (norm_nonneg _)).trans_eq ?_
        ring
      · exact v
    · exact v
  · have e := c.2.2.2.2 y.1 (lt_of_not_ge g).le
    rw [lineCost,ite_eq_right g]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [restrictSlot_value]
    split
    · change gradientSlot r f V B a h (tube θ ρ χ) i (t,stack x y.1,y.2) ≤ _
      unfold gradientSlot
      split
      · change tube θ ρ χ (t,stack x y.1) * _ * _ * _ * _ ≤ _
        simp [tube,spatial,stack_axis,e]
      · exact le_rfl
    · exact le_rfl

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
