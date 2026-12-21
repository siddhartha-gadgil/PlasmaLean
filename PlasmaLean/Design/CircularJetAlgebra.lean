/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJetBounds

/-! # Algebra of periodic derivative bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation

variable {n l m : ℕ} {d A B : ℝ} {f g : ℝ → ℝ}

theorem Jet.mul (a : Jet n l d A f) (b : Jet n l d B g) (hd : 1 ≤ d) :
    Jet n l d (2^n*A*B) (fun x => f x * g x) := by
  refine ⟨a.smooth.mul b.smooth,a.period.mul b.period,?_⟩
  intro j hj t
  have hi : (j : WithTop ℕ∞) ≤ ↑n := by exact_mod_cast hj
  have ha := a.nonneg
  have hb := b.nonneg
  have dp : 0 ≤ d := by linarith
  change ‖iteratedDeriv j (f*g) t‖ ≤ _
  rw [iteratedDeriv_mul (a.smooth.of_le hi).contDiffAt (b.smooth.of_le hi).contDiffAt]
  refine (norm_sum_le ..).trans (le_trans (b := ∑ i ∈ Finset.range (j+1),
    (j.choose i:ℝ)*(A*B*d^(j-l))) (Finset.sum_le_sum ?_) ?_)
  · intro i h
    have ij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp h)
    rw [norm_mul,norm_mul,Real.norm_natCast]
    calc
      _ ≤ ((j.choose i:ℝ)*(A*d^(i-l)))*(B*d^(j-i-l)) := by
        gcongr
        · exact a.bound _ (ij.trans hj) t
        · exact b.bound _ (by omega) t
      _ = (j.choose i:ℝ)*(A*B*d^((i-l)+(j-i-l))) := by rw [pow_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by omega)) (by positivity)
  · rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    simp only [← mul_assoc]
    gcongr
    norm_num

theorem Jet.add (a : Jet n l d A f) (b : Jet n l d B g) :
    Jet n l d (A+B) (fun x => f x + g x) := by
  refine ⟨a.smooth.add b.smooth,a.period.add b.period,?_⟩
  intro j hj t
  have hi : (j : WithTop ℕ∞) ≤ ↑n := by exact_mod_cast hj
  change ‖iteratedDeriv j (f+g) t‖ ≤ _
  rw [iteratedDeriv_add (a.smooth.of_le hi).contDiffAt (b.smooth.of_le hi).contDiffAt,add_mul]
  exact (norm_add_le ..).trans (add_le_add (a.bound j hj t) (b.bound j hj t))

theorem Jet.sub (a : Jet n l d A f) (b : Jet n l d B g) :
    Jet n l d (A+B) (fun x => f x - g x) := by
  refine ⟨a.smooth.sub b.smooth,a.period.sub b.period,?_⟩
  intro j hj t
  have hi : (j : WithTop ℕ∞) ≤ ↑n := by exact_mod_cast hj
  change ‖iteratedDeriv j (f-g) t‖ ≤ _
  rw [iteratedDeriv_sub (a.smooth.of_le hi).contDiffAt (b.smooth.of_le hi).contDiffAt,add_mul]
  exact (norm_sub_le ..).trans (add_le_add (a.bound j hj t) (b.bound j hj t))

theorem Jet.scale (a : Jet n l d A f) (c : ℝ) :
    Jet n l d (|c| *A) (fun x => c*f x) := by
  refine ⟨contDiff_const.mul a.smooth,fun t => congrArg (c*·) (a.period t),?_⟩
  intro j hj t
  have hi : (j : WithTop ℕ∞) ≤ ↑n := by exact_mod_cast hj
  rw [iteratedDeriv_const_mul c (a.smooth.of_le hi).contDiffAt,norm_mul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (a.bound j hj t) (abs_nonneg _)

theorem Jet.const (c : ℝ) (hd : 1 ≤ d) :
    Jet n l d |c| (fun _ => c) := by
  refine ⟨contDiff_const,fun _ => rfl,?_⟩
  intro j _ t
  rw [iteratedDeriv_const]
  split
  · subst j; simp
  · have : 0 ≤ d := by linarith
    rw [norm_zero]; positivity

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
