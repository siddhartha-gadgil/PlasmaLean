/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastPrice

/-! # Weighted high momentum and angular entropy as a single differential inequality -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

/-- Gronwall with an interior derivative and continuity at the endpoints. -/
theorem growth {T G : ℝ} {Y : ℝ → ℝ} (p : 0 ≤ T)
    (c : Continuous Y) (d : ∀ t ∈ Ioo 0 T,
      ∃ u, HasDerivAt Y u t ∧ u ≤ G * Y t) :
    Y T ≤ Y 0 * Real.exp (G * T) := by
  let g := fun t => Y t * Real.exp (-(G * t))
  have r (t) (ht : t ∈ interior (Icc 0 T)) : DifferentiableAt ℝ g t ∧ deriv g t ≤ 0 := by
    rw [interior_Icc] at ht
    obtain ⟨u,b,h⟩ := d t ht
    have a := b.mul (((hasDerivAt_id' t).const_mul G).neg.exp)
    refine ⟨a.differentiableAt,a.deriv.trans_le ?_⟩
    simp only [Pi.neg_apply,mul_one]
    linarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (-(G*t))).le]
  have j := antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    (show Continuous g by unfold g; fun_prop).continuousOn
    (fun t ht => (r t ht).1.differentiableWithinAt) (fun t ht => (r t ht).2)
    (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p
  simpa only [g,mul_zero,neg_zero,Real.exp_zero,mul_one,div_one,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos (G*T))] using j

def potential (A : ℝ≥0) (P C κ : ℝ) (x : Total) :=
  stock P x + κ * (massFunctional x + massFunctional ((Entropy.quadratic A).lift x) + C)

theorem potential_cont (A : ℝ≥0) (P C κ : ℝ) : Continuous (potential A P C κ) := by
  let b := Entropy.quadratic A
  have c : Continuous b.lift := (b.lip.lipschitzWith_compLp b.zero).continuous
  exact (stock P).continuous.add (continuous_const.mul ((massFunctional.continuous.add
    (massFunctional.continuous.comp c)).add continuous_const))

theorem budget {w f d n l u v V X J K C A κ : ℝ}
    (p : 0 ≤ V) (k : 0 ≤ κ) (r : 0 ≤ K) (a : 0 ≤ A) (g : 0 ≤ C)
    (m : 0 ≤ X) (t : 0 ≤ J) (s : 0 ≤ l)
    (b : w ≤ K * V) (e : f ≤ κ * (l+C))
    (y : d ≤ K * X) (z : n ≤ 2*A*(K*X)) (h₁ : u = w+f + κ*(d+(n-2*l)))
    (h₂ : v = V + κ * (X+J+C)) :
    u ≤ (1+(1+2*A)*K) * v := by
  rw [h₁,h₂]
  have i := mul_le_mul_of_nonneg_left (add_le_add y (sub_le_sub z (le_refl (2*l)))) k
  have j := mul_nonneg k s
  have b₁ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (1+2*A)*K) k) g
  have b₂ := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 1+(1+2*A)*K) k) t
  linarith only [i,j,b₁,b₂,b,e,mul_nonneg k m,p,mul_nonneg (mul_nonneg a r) p]

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
