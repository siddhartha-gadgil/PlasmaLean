/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnFrontProbe

/-! # Mass of the front test at launch and in spacetime -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Front
open Flight Flight.Species

variable {k σ η T : ℝ} {x : ℝ × ℝ}

theorem early (k : ℝ) (h : age σ η x < -1) :
    probe k σ η x = 0 ∧ fderiv ℝ (probe k σ η) x = 0 := by
  have c : Continuous (age σ η) := by unfold age; fun_prop
  have a : probe k σ η =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds h)] with y hy
    rw [probe,profile_off (.inl (show age σ η y < -1 from hy).le),mul_zero]
  exact ⟨a.eq_of_nhds,by rw [a.fderiv_eq,fderiv_fun_const]⟩

theorem location (pk : 0 ≤ k) (s : |σ| = 1) (p : 0 < η) (h : probe k σ η x ≠ 0) :
    |x.2-σ*x.1| ≤ (k+1)*η := by
  have j : ¬ (age σ η x ≤ -1 ∨ k+1 ≤ age σ η x) :=
    fun n => h (by rw [probe,profile_off n,mul_zero])
  rw [not_or,not_le,not_le,age,lt_div_iff₀ p,div_lt_iff₀ p] at j
  have t : |x.2-σ*x.1| = |x.1-σ*x.2| := by
    rcases eq_or_eq_neg_of_abs_eq s with l|l <;>
      rw [l] <;> simp [sub_eq_add_neg,add_comm]
    exact abs_sub_comm _ _
  rw [t,abs_le]
  exact ⟨by nlinarith [j.1],j.2.le⟩

theorem window (pk : 0 ≤ k) (s : |σ| = 1) (p : 0 < η) (T : ℝ) :
    ∀ t ∈ Icc 0 T, ∀ z, T+(k+1)*η < |z| → probe k σ η (t,z) = 0 := by
  intro t ht z hz
  by_contra h
  have a := location pk s p h
  change |z-σ*t| ≤ _ at a
  have b := abs_sub_abs_le_abs_sub z (σ*t)
  rw [abs_mul,s,abs_of_nonneg ht.1,one_mul] at b
  linarith [ht.2]

theorem probe_bound (k σ η : ℝ) (x : ℝ × ℝ) : probe k σ η x ≤ exp 1 := by
  have b : beta x.2 ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sqrt_nonneg _))
  exact (mul_le_of_le_one_left (profile_pos _ _) b).trans (profile_le k _)

def cost (k : ℝ) := 2*(k+1)*exp 1

theorem slice (pk : 0 ≤ k) (s : |σ| = 1) (p : 0 < η) (t : ℝ) :
    (∫ z, probe k σ η (t,z)) ≤ cost k * η := by
  let I := Icc (σ*t-(k+1)*η) (σ*t+(k+1)*η)
  have b : ∀ z, probe k σ η (t,z) ≠ 0 → z ∈ I := by
    intro z h
    have a := abs_le.mp (location pk s p h)
    change -( (k+1)*η ) ≤ z-σ*t ∧ z-σ*t ≤ _ at a
    exact ⟨by linarith [a.1],by linarith [a.2]⟩
  have e : (∫ z, probe k σ η (t,z)) = ∫ z in I, probe k σ η (t,z) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      by_contra fun nz => hz (b z nz)).symm
  rw [e]
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => probe_pos k σ η (t,z))
    (integrableOn_const (show volume I ≠ ⊤ from measure_Icc_lt_top.ne))
    (ae_of_all _ fun z => probe_bound k σ η (t,z))).trans_eq ?_
  dsimp only [I]
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by nlinarith)]
  unfold cost
  ring

theorem cost_pos (pk : 0 ≤ k) : 0 < cost k := by unfold cost; positivity

theorem spacetime (pk : 0 ≤ k) (s : |σ| = 1) (p : 0 < η) (h : 0 ≤ T) :
    (∫ x, probe k σ η x ∂Planar.slab T) ≤ T * (cost k * η) := by
  have u := cost_pos pk
  by_cases a : Integrable (probe k σ η) (Planar.slab T)
  · unfold Planar.slab at a ⊢
    rw [integral_prod _ a]
    refine (integral_mono a.integral_prod_left
      (integrableOn_const (show volume (Ioc (0:ℝ) T) ≠ ⊤ from measure_Ioc_lt_top.ne))
      (slice pk s p)).trans_eq ?_
    simp [Real.volume_real_Ioc,h]
  rw [integral_undef a]
  positivity

end Front
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
