/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSignedReduced
public import PlasmaLean.Design.CircularFrameFactors
public import PlasmaLean.Design.CircularBaseData

/-! # A correction under differentiability and sign conditions alone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {τ s r c ε : ℝ} {E : Plane → Plane}

def RegularPeriodic (n : ℕ) (f : ℝ → ℝ) :=
  ContDiff ℝ n f ∧ Function.Periodic f (2*π)

private theorem smooth_gauge {A : ℝ → ℝ}
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) (size : |s| ≤ 1)
    (ha : ∀ x, 0 < A x)
    (bound : ∀ x, |Real.log (A x) / s^2| ≤ 1/2)
    (hl : RegularPeriodic 9 (fun x => Real.log (A x) / s^2)) :
    ∃ (g : ℝ → ℝ) (μ : ℝ), RegularPeriodic 6 g ∧ (∀ x, 0 < g x) ∧
      1/4 ≤ μ ∧ ∀ x, A x * g x = g (x+shift τ s r) * μ := by
  let L := fun x => Real.log (A x) / s^2
  obtain ⟨m,fm⟩ := smooth_fourier τ (f := L) (hl.1.of_le (by norm_num)) hl.2
  have hm := fm.mean_bound (fun x => (abs_le.mp (bound x)).1) (fun x => (abs_le.mp (bound x)).2)
  have one : (1:ℝ)/4 ≤ 1 := by norm_num
  obtain ⟨v,hv⟩ := fm.solve hf ht hs one
  change Centered s (shift τ s r) 1 m L v at hv
  have cv := hv.regular_order hf ht hs one 6 (by simpa [L] using hl.1)
  refine ⟨fun t => Real.exp (v t),Real.exp (s^2*m),⟨by fun_prop,
    fun t => congrArg Real.exp (hv.2.1 t)⟩,fun _ => Real.exp_pos _,?_,?_⟩
  · have sq : s^2 ≤ 1 := by nlinarith [sq_abs s,abs_nonneg s]
    have lo := mul_le_mul_of_nonneg_left hm.1 (sq_nonneg s)
    linarith [Real.add_one_le_exp (s^2*m)]
  · intro x
    have e := hv.2.2 x
    unfold L at e
    rw [one_mul,mul_sub,mul_div_cancel₀ _ (pow_ne_zero 2 hs)] at e
    have eq : Real.log (A x) + v x = v (x+shift τ s r) + s^2*m := by linarith
    simpa only [Real.exp_add,Real.exp_log (ha x)] using congrArg Real.exp eq

/-- A gauge, two scalar mean equations and five centered Fourier solves
suffice. The hypotheses refer only to the untransformed coefficients. -/
theorem correct_frame {X W : ℝ → Plane}
    (hf : GoodFrequency τ s r) (ht : τ ≠ 0) (hs : s ≠ 0) (size : |s| ≤ 1)
    (hw : ∀ t, (W (t+shift τ s r)).1 ≠ 0)
    (ha : ∀ x, 0 < multiplier τ s (shift τ s r) E X W x)
    (bound : ∀ x, |logFactor τ s (shift τ s r) E X W x| ≤ 1/2)
    (hl : RegularPeriodic 9 (logFactor τ s (shift τ s r) E X W))
    (hn : RegularPeriodic 6 (normalRhs τ s (shift τ s r) c E X W (fun _ => 1)))
    (hd : RegularPeriodic 6 (angleRhs τ s (shift τ s r) c E X W))
    (hk : RegularPeriodic 6 (shear τ (shift τ s r) E X W (fun _ => 1)))
    (sign : ∀ x, 0 < τ * shear τ (shift τ s r) E X W (fun _ => 1) x) :
    ∃ (ξ h : ℝ → ℝ) (b : ℝ), Continuous ξ ∧ Continuous h ∧
      Function.Periodic ξ (2*π) ∧ Function.Periodic h (2*π) ∧
      FrameStep τ s (shift τ s r) c E X W ξ h b := by
  let Ω := shift τ s r
  obtain ⟨g,μ,cg,pg,hm,eq⟩ := smooth_gauge hf ht hs size ha bound hl
  let P := fun t => (g (t+Ω))⁻¹
  have cp : ContDiff ℝ 6 P :=
    (cg.1.comp (f := fun t => t+Ω) (by fun_prop)).inv (fun t => (pg _).ne')
  have pp : Function.Periodic P (2*π) := by
    intro t
    unfold P
    rw [add_right_comm t,cg.2 (t+Ω)]
  have eb : normalRhs τ s Ω c E X W g =
      fun x => normalRhs τ s Ω c E X W (fun _ => 1) x * P x := by
    funext x; simp [normalRhs,P,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  have ec : shear τ Ω E X W g = fun x => shear τ Ω E X W (fun _ => 1) x * g x := by
    funext x; simp [shear,div_mul_eq_mul_div]
  obtain ⟨ξ,η,b,cx,cy,px,py,sol⟩ := solve_signed_reduced hf ht hs hm
    (hn.1.mul cp) cp (hd.1.of_le (by norm_num)) ((hk.1.mul cg.1).of_le (by norm_num))
    (hn.2.mul pp) pp hd.2 (hk.2.mul cg.2) (fun x => inv_pos.mpr (pg _))
    (fun x => by rw [← mul_assoc]; exact mul_pos (sign x) (pg x))
  dsimp only [Ω] at eb ec
  rw [← eb,← ec] at sol
  exact ⟨ξ,_,b,cx,cg.1.continuous.mul cy,px,cg.2.mul py,sol.frame hs hw pg eq⟩

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
