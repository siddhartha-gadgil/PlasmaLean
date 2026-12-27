/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelKernelGaussian

/-! # One-sided smooth radial approximations of the upper majorant -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology
open scoped ContDiff

/-- One-sided transition with value one exactly at the specified node. -/
def rise (n : ℕ) (x : ℝ) (i : ℕ) := smoothTransition (1+n*(x-node i))

/-- Smooth approximation of a half-open panel. -/
def band (n : ℕ) (x : ℝ) (i : ℕ) := rise n x i-rise n x (i+1)

/-- Smooth approximation of the majorant as a function of energy. -/
def profile (n : ℕ) (x : ℝ) := ∑ i ∈ grid, band n x i*upper i

/-- Telescoping bounds the sum of all nonnegative panel weights, including
when many transition regions overlap. -/
theorem profile_range (n : ℕ) (x : ℝ) : profile n x ∈ Icc (0:ℝ) 16.9 := by
  have b (i : ℕ) (g : i ∈ grid) : 0 ≤ band n x i := by
    apply sub_nonneg.mpr
    exact smoothTransition.monotone (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (node_bounds g).2.2.2.2.1.le _) (Nat.cast_nonneg n)))
  have s : ∑ i ∈ grid, band n x i ≤ 1 := by
    have k := Finset.sum_Ico_sub (rise n x) (by norm_num : 256 ≤ (2624:ℕ))
    have z : (∑ i ∈ grid, band n x i) = -(rise n x 2624-rise n x 256) := by
      rw [← k,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => (neg_sub _ _).symm
    rw [z,neg_sub]
    exact (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)
  refine ⟨Finset.sum_nonneg fun i g => mul_nonneg (b i g)
    ((panel_order g).1.trans (panel_order g).2),?_⟩
  refine le_trans (b := (∑ i ∈ grid, band n x i)*16.9) ?_
    (mul_le_of_le_one_left (by norm_num) s)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i g => mul_le_mul_of_nonneg_left (peak i g) (b i g)

/-- Each transition is exactly one at and to the right of its limiting jump. -/
theorem rise_right {i n : ℕ} {x : ℝ} (h : node i ≤ x) : rise n x i = 1 :=
  smoothTransition.one_of_one_le (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h)))

/-- At a fixed point strictly to the left, the transition eventually vanishes. -/
theorem rise_left {i : ℕ} {x : ℝ} (h : x < node i) :
    ∀ᶠ n : ℕ in atTop, rise n x i = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(node i-x)))] with n hn
  apply smoothTransition.zero_of_nonpos
  have v := (div_le_iff₀ (sub_pos.mpr h)).mp hn
  linarith only [v]

/-- Eventual equality holds at every energy, even at all internal panel nodes. -/
theorem profile_eq (x : ℝ) : ∀ᶠ n : ℕ in atTop, profile n x = step upper x := by
  have a : ∀ᶠ n : ℕ in atTop, ∀ i ∈ grid,
      band n x i*upper i = (panel i).indicator (fun _ => upper i) x := by
    rw [eventually_all_finset]
    intro i hi
    rcases lt_or_ge x (node i) with h|h
    · filter_upwards [rise_left h,rise_left (h.trans (node_bounds hi).2.2.2.2.1)] with n u v
      rw [indicator_of_notMem (fun p => h.not_ge p.1 : x ∉ panel i),band,u,v,sub_self,zero_mul]
    rcases lt_or_ge x (right i) with w|w
    · filter_upwards [rise_left w] with n u
      rw [indicator_of_mem (show x ∈ panel i from ⟨h,w⟩),band,rise_right h,u,sub_zero,one_mul]
    · exact Eventually.of_forall fun n => by
        rw [indicator_of_notMem (fun p => w.not_gt p.2 : x ∉ panel i),band,
          rise_right h,rise_right w,sub_self,zero_mul]
  exact a.mono fun _ hn => Finset.sum_congr rfl hn

/-- Radial, uniformly bounded, smooth compact approximants, converging
pointwise everywhere under the same Gaussian coordinates. -/
theorem approximate {θ : ℝ} (ht : θ ∈ Icc (15:ℝ) 15.01) :
    ∃ f : ℕ → Space → ℝ,
      (∀ n, ContDiff ℝ ∞ (f n) ∧ HasCompactSupport (f n) ∧
        (∃ g : ℝ → ℝ, ∀ x, f n x = g ‖x‖) ∧ (∀ x, f n x ∈ Icc (0:ℝ) 16.9)) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (step upper (energyAt θ x))) := by
  refine ⟨fun n x => profile n (energyAt θ x),?_,
    fun x => tendsto_const_nhds.congr' ((profile_eq (energyAt θ x)).mono
      fun _ h => h.symm)⟩
  intro n
  refine ⟨?_,?_,⟨fun r => profile n (θ*r^2),fun _ => rfl⟩,fun _ => profile_range n _⟩
  · have c (i : ℕ) : ContDiff ℝ ∞ (fun x => rise n (energyAt θ x) i) := by
      apply smoothTransition.contDiff.comp
      unfold energyAt
      exact contDiff_const.add (contDiff_const.mul ((contDiff_const.mul
        (contDiff_id.norm_sq ℝ)).sub contDiff_const))
    exact ContDiff.sum fun i _ => ((c i).sub (c (i+1))).mul contDiff_const
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3:ℝ)) ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    by_contra! h
    have y : 82 ≤ energyAt θ x := by
      unfold energyAt
      have p : (9:ℝ) ≤ ‖x‖^2 := by nlinarith only [h]
      exact (show (82:ℝ) ≤ 15*9 by norm_num).trans (mul_le_mul ht.1 p (by norm_num)
        (by linarith only [ht.1]))
    apply hx
    refine Finset.sum_eq_zero fun i g => ?_
    obtain ⟨_,b,_,_,e,_⟩ := node_bounds g
    rw [band,rise_right (e.le.trans (b.trans y)),rise_right (b.trans y),sub_self,zero_mul]

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
