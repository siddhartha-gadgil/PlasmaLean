/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCombineSlot

/-! # Combining the six species estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption

variable {T K B : ℝ} {F G : Fin 6 → ℝ → ℝ} {V ψ : ℝ → ℝ}

theorem terminal_mul (m : IntegrableOn V (Ioc 0 T)) (c : Continuous ψ) :
    IntegrableOn (fun t => ψ t * V t) (Ioc 0 T) := by
  obtain ⟨k,a⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) T) c.continuousOn
  exact m.bdd_mul c.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono
    fun t ht => a t (Ioc_subset_Icc_self ht))

theorem source_cost {f : ℝ → ℝ} (pt : 0 < T) (k : 0 ≤ K) (h : Terminal T ψ)
    (m : IntegrableOn V (Ioc 0 T)) (n : ∀ t, 0 ≤ f t)
    (u : ∀ᵐ t ∂volume.restrict (Ioc 0 T), f t ≤ V t + K*(1+V t)) :
    (∫ t in Ioc 0 T, ψ t * f t) ≤ K*T + (1+K)*(∫ t in Ioc 0 T, ψ t * V t) := by
  have i := terminal_mul m h.smooth.continuous
  have j : Integrable (fun _ => K) (volume.restrict (Ioc 0 T)) := integrable_const _
  have e : (∫ t in Ioc 0 T, K + (1+K)*(ψ t * V t)) = K*T + (1+K)*(∫ t in Ioc 0 T, ψ t * V t) := by
    rw [integral_add j (i.const_mul _),integral_const_mul,setIntegral_const,Real.volume_real_Ioc,
      sub_zero,max_eq_left pt.le,smul_eq_mul,mul_comm T]
  refine le_trans (integral_mono_of_nonneg ?_ (j.add (i.const_mul (1+K))) ?_) e.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (h.range t (Ioc_subset_Icc_self ht)).1 (n t)
  filter_upwards [u,ae_restrict_mem measurableSet_Ioc] with t ht a
  have y := h.range t (Ioc_subset_Icc_self a)
  change ψ t * f t ≤ K + (1+K)*(ψ t * V t)
  exact (mul_le_mul_of_nonneg_left ht y.1).trans
    (by linarith only [mul_le_of_le_one_left k y.2])

theorem assemble_slots (pt : 0 < T) (k : 0 ≤ K) (b : 1 ≤ B)
    (m : ∀ i, IntegrableOn (F i) (Ioc 0 T)) (s : ∀ t, V t = ∑ i, F i t)
    (n : ∀ i t, 0 ≤ F i t + G i t)
    (u : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ i, F i t + G i t ≤ V t + K*(1+V t))
    (C : Fin 6 → ℝ) (c : ∀ i, 0 ≤ C i)
    (w : ∀ i ψ, Terminal T ψ → (∀ t ∈ Icc 0 T, deriv ψ t ≤ 0) →
      (∫ t in Ioc 0 T, (-deriv ψ t)*F i t) ≤ C i*B +
        C i * ∫ t in Ioc 0 T, ψ t * (F i t + G i t)) :
    TestBound T ((∑ i, C i)*(1+K)) ((∑ i, C i)*(1+K*T)*B) V := by
  intro ψ h a
  have iV : IntegrableOn V (Ioc 0 T) := by
    rw [funext s]
    exact integrable_finsetSum _ (fun j _ => m j)
  have cd := (h.smooth.continuous_deriv (by simp)).neg
  have eq : (∫ t in Ioc 0 T, (-deriv ψ t)*V t) =
      ∑ i, ∫ t in Ioc 0 T, (-deriv ψ t)*F i t := by
    simp_rw [s,Finset.mul_sum]
    exact integral_finsetSum _ fun i _ => terminal_mul (m i) cd
  rw [eq]
  let I := ∫ t in Ioc 0 T, ψ t * V t
  calc
    _ ≤ ∑ i, C i * (B + (K*T+(1+K)*I)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_add (C i) B]
      exact (w i ψ h a).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (source_cost pt k h iV (n i) (u.mono fun _ ht => ht i)) (c i)))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have y := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => c i)
      change _ ≤ _ + _ * I
      linarith only [mul_le_mul_of_nonneg_left b
        (by positivity : 0 ≤ (∑ i, C i)*K*T)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
