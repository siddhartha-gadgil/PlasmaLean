/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTailNormSplit

/-! # Pointwise density, current and tail moments with integer exponents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Tail
open Fields Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

theorem C_pos : 0 < C := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one

namespace Slice
variable {f : Space → ℝ} {F R : ℝ} (s : Slice F f)
include s

theorem nonneg : 0 ≤ mass f ∧ 0 ≤ current f :=
  ⟨integral_nonneg_of_ae (s.cap.mono fun _ h => h.1),
    integral_nonneg_of_ae (s.cap.mono fun _ h => mul_nonneg (norm_nonneg _) h.1)⟩

theorem powers (pf : 0 < F) :
    (mass f)^5 ≤ C^5*F^2*(energy f)^3 ∧
    (current f)^5 ≤ C^5*F*(energy f)^4 := by
  rcases s.pos.eq_or_lt with z|p
  · have ae := (integral_eq_zero_iff_of_nonneg_ae
      (s.cap.mono fun v h => mul_nonneg (sq_nonneg ‖v‖) h.1) s.fin).mp z.symm
    have nz : ∀ᵐ v : Space ∂volume, v ≠ 0 := by simp [ae_iff]
    have a : f =ᵐ[volume] 0 := by
      filter_upwards [ae,nz] with v h n
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr n))
    have b : (fun v : Space => ‖v‖*f v) =ᵐ[volume] 0 := by
      filter_upwards [a] with v h
      simp [h]
    rw [mass,current,integral_congr_ae a,integral_congr_ae b,← z]
    simp
  let r := (energy f/F)^(1/5:ℝ)
  have pr : 0 < r := by unfold r; positivity
  have e : r^5*F = energy f := by
    have q := Real.rpow_inv_natCast_pow (div_pos p pf).le (n:=5) (by norm_num)
    norm_num only [Nat.cast_ofNat] at q
    unfold r
    rw [q,div_mul_cancel₀ _ pf.ne']
  have eq : r^5*F*volume.real (ball (0 : Space) 1)+energy f = C*F*r^5 := by
    rw [← e,C]
    ring
  obtain ⟨a,b⟩ := s.split r pr
  rw [eq] at a b
  have m : mass f ≤ C*F*r^3 := by
    apply (mul_le_mul_iff_right₀ (pow_pos pr 2)).mp
    exact a.trans_eq (by ring)
  have j : current f ≤ C*F*r^4 := by
    apply (mul_le_mul_iff_right₀ pr).mp
    exact b.trans_eq (by ring)
  rw [← e]
  exact ⟨(pow_le_pow_left₀ s.nonneg.1 m 5).trans_eq (by ring),
    (pow_le_pow_left₀ s.nonneg.2 j 5).trans_eq (by ring)⟩

theorem tail_mass (pr : 0 < R) :
    0 ≤ outside R f ∧ outside R f ≤ mass f ∧ R^2*outside R f ≤ energy f := by
  have n : 0 ≤ᵐ[volume] f := s.cap.mono fun _ h => h.1
  have g := s.integrable.1.indicator (measurableSet_closedBall (x:=(0 : Space)) (ε:=R)).compl
  rw [outside,← integral_indicator measurableSet_closedBall.compl,← integral_const_mul]
  refine ⟨integral_nonneg_of_ae ?_,integral_mono_ae g s.integrable.1 ?_,
    integral_mono_ae (g.const_mul _) s.fin ?_⟩
  all_goals
    filter_upwards [n] with v hv
    change 0 ≤ f v at hv
    by_cases b : v ∈ (closedBall (0 : Space) R)ᶜ
    · simp only [indicator_of_mem b]
      first | exact hv | exact le_rfl | (simp only [mem_compl_iff,mem_closedBall,dist_zero_right,not_le] at b; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pr.le b.le 2) hv)
    · simp only [indicator_of_notMem b,mul_zero]
      first | exact hv | exact le_rfl | positivity

theorem tail_power (pf : 0 < F) (pr : 0 < R) :
    (outside R f)^12 ≤ (C^5*F^2/R^14)*(energy f)^10 := by
  obtain ⟨n,m,e⟩ := s.tail_mass pr
  have a := (pow_le_pow_left₀ n m 5).trans (s.powers pf).1
  have b := pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) n) e 7
  have q := mul_le_mul a b (by positivity) ((by positivity : 0 ≤ outside R f ^ 5).trans a)
  field_simp
  convert q using 1 <;> ring

end Slice

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Tail
