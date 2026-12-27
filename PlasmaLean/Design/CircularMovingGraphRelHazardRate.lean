/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphBurnEvolution
public import PlasmaLean.Design.CircularMovingGraphBurnHazardTangent

public import PlasmaLean.Design.CircularMovingGraphRelHazardSquares

/-! # Initial hazard and intensity bounds for the accepted channel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {q t : ℝ} {u v : ℝ → Space → ℝ}
   (hc : c ∈ Icc 52000 52002) (ht : θ ∈ Icc (15:ℝ) 15.01)
   (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)

include hc ht in
theorem depletion_exists (scale : q ∈ Icc 0.009 0.01) :
    ∃ u v, Depletion (law ht) (law ht) q 10 (kernel c θ) u v := by
  obtain ⟨m,s,_⟩ := cut hc ht
  exact exists_depletion scale (by norm_num) (kernel_measurable _ _)
    (physical_bound hc (by linarith [ht.1])).2
    ⟨(by norm_num : (2.54:ℝ) ≤ 2.549).trans m.1.le,
      m.2.trans (by norm_num)⟩ (s.le.trans (by norm_num))

include hc ht d

theorem hazard_lt :
    effective (law ht) (law ht) q (kernel c θ) u v 0 < 0.043 := by
  have m := (cut hc ht).1.1
  rw [initial_squares d,div_lt_iff₀ ((by norm_num : (0:ℝ) < 2.549).trans m)]
  have pos : 0 ≤ squares (law ht) (law ht) (kernel c θ) :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  exact lt_of_le_of_lt (mul_le_mul (by linarith [d.scale.2] : q/2 ≤ 0.005)
    (major_squares hc ht) pos (by norm_num))
    (lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left m.le (by norm_num : (0:ℝ) ≤ 0.043)))

theorem initial_intensity :
    eventRate (law ht) (law ht) q (kernel c θ) u v 0 ∈ Ioo (0.009*2.549/4) 0.00652 := by
  simp only [eventRate,d.init₁,d.init₂,mul_one]
  obtain ⟨m,p⟩ := (cut hc ht).1
  have lo : 0.009 / 4 ≤ q/4 := by linarith [d.scale.1]
  have hi : q/4 ≤ 0.01 / 4 := by linarith [d.scale.2]
  exact ⟨lt_of_eq_of_lt (by norm_num : (0.009:ℝ)*2.549/4 = 0.009/4 * 2.549)
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos lo m (by norm_num) (by linarith)),
    lt_of_le_of_lt (mul_le_mul hi p.le ((by norm_num : (0:ℝ) ≤ 2.549).trans m.le)
      (by norm_num)) (by norm_num)⟩

theorem lower_exp (h : t ∈ Icc (0:ℝ) 10) :
    (0.009*2.549/4) * Real.exp (-0.043*t) ≤
      eventRate (law ht) (law ht) q (kernel c θ) u v t := by
  have z := left_mem_Icc.mpr d.duration.1
  have w := rate_support d z h
  rw [sub_zero] at w
  rw [mul_comm]
  exact (mul_le_mul (Real.exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left (hazard_lt hc ht d).le h.1]))
    (initial_intensity hc ht d).1.le (by norm_num) (Real.exp_pos _).le).trans w

theorem intensity (h : t ∈ Icc (0:ℝ) 10) :
    eventRate (law ht) (law ht) q (kernel c θ) u v t ∈ Ioo 0.0037 0.00652 := by
  have l : 0.65 ≤ Real.exp (-0.043*t) :=
    tangent_constants.1.trans (Real.exp_le_exp.mpr (by linarith [h.2]))
  exact ⟨(by linarith : 0.0037 < (0.009*2.549/4) * Real.exp (-0.043*t)).trans_le
    (lower_exp hc ht d h),lt_of_le_of_lt (rate_compare d (hazard_lt hc ht d).le
      (left_mem_Icc.mpr d.duration.1) h h.1).1 (initial_intensity hc ht d).2⟩

/-- Cumulative events per initial electron. Each event consumes one
deuteron and one triton. -/
theorem burn_lt (h : t ∈ Icc (0:ℝ) 10) :
    (∫ s in (0:ℝ)..t, eventRate (law ht) (law ht) q (kernel c θ) u v s) < 0.0652 := by
  have z := left_mem_Icc.mpr d.duration.1
  have i : IntervalIntegrable (eventRate (law ht) (law ht) q (kernel c θ) u v) volume 0 t := (d.continuous_eventRate.mono (Icc_subset_Icc_right h.2)).intervalIntegrable_of_Icc h.1
  have j := intervalIntegral.integral_mono_on h.1 i (intervalIntegrable_const (c :=
    eventRate (law ht) (law ht) q (kernel c θ) u v 0)) (fun s hs =>
      (rate_compare d (hazard_lt hc ht d).le z (Icc_subset_Icc_right h.2 hs) hs.1).1)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at j
  exact j.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h.2 (rate_pos d z).le)
    (by linarith only [(initial_intensity hc ht d).2]))

/-- Ten-second absorbed gain for the stated 50 keV preparation charge. -/
theorem gain :
    16.398 < 17589*(∫ s in (0:ℝ)..10, eventRate (law ht) (law ht) q (kernel c θ) u v s)/50 := by
  let B := fun s : ℝ => (0.009*2.549/4) / 0.043 * (1 - Real.exp (-0.043*s))
  have db (s : ℝ) : HasDerivAt B ((0.009*2.549/4) * Real.exp (-0.043*s)) s := by
    convert ((((hasDerivAt_id' s).const_mul (-0.043)).exp.const_sub 1).const_mul
      ((0.009*2.549/4) / 0.043)) using 1
    ring
  have ie : IntervalIntegrable (fun s : ℝ => (0.009*2.549/4) * Real.exp (-0.043*s)) volume 0 10 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have l := intervalIntegral.integral_mono_on d.duration.1 ie
    (d.continuous_eventRate.intervalIntegrable_of_Icc d.duration.1) (fun _ => lower_exp hc ht d)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => db s) ie,
    show B 0 = 0 by simp [B],sub_zero] at l
  have a := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.43) 9
  norm_num [Finset.sum_range_succ,Nat.factorial] at a
  have e : Real.exp (-0.043*10) ≤ 1/Real.exp 0.43 := by
    rw [show (-0.043:ℝ)*10 = -0.43 by norm_num,Real.exp_neg,one_div]
  have z := (le_div_iff₀ (Real.exp_pos _)).mp e
  have b := mul_le_mul_of_nonneg_left a (Real.exp_pos (-0.043*10)).le
  unfold B at l
  norm_num at z b l ⊢
  linarith only [z,b,l]

omit hc ht d in
/-- A common calibrated launch supplies the homogeneous fuel solution and
(K3) for every admissible intensity and cross-section coefficient. -/
theorem calibrated_K3 :
    ∃ θ, ∃ h : θ ∈ Icc (15:ℝ) 15.01, Launch (law h) (capped θ) ∧
      ∀ c ∈ Icc (52000:ℝ) 52002, ∀ q ∈ Icc (0.009:ℝ) 0.01,
        ∃ u v, Depletion (law h) (law h) q 10 (kernel c θ) u v ∧
          effective (law h) (law h) q (kernel c θ) u v 0 < 0.043 ∧
          let R := eventRate (law h) (law h) q (kernel c θ) u v
          (∀ t ∈ Icc (0:ℝ) 10, R t ∈ Ioo 0.0037 0.00652 ∧
            (0.009*2.549/4)*Real.exp (-0.043*t) ≤ R t ∧
            (∫ s in (0:ℝ)..t, R s) < 0.0652) ∧
          16.398 < 17589*(∫ s in (0:ℝ)..10, R s)/50 := by
  obtain ⟨θ,h,l,_⟩ := calibrated
  refine ⟨θ,h,l,fun c a q b => ?_⟩
  obtain ⟨u,v,e⟩ := depletion_exists a h b
  exact ⟨u,v,e,hazard_lt a h e,fun _ z =>
    ⟨intensity a h e z,lower_exp a h e z,burn_lt a h e z⟩,gain a h e⟩

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
