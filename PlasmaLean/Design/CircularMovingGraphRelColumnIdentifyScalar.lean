/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnIdentifyProbe

/-! # Weak current limits determine every driven scalar mode -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column
open Planar.Line
open Metric

def WeakCurrent (J : ℕ → ℝ × ℝ → Space) (Y : ℝ × ℝ → Space) (S : ℝ) : Prop :=
  ∀ t ∈ Ico 0 S, ∀ j : Fin 3, ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    Tendsto (fun n => ∫ z, ψ z * J n z j ∂Planar.slab t) atTop
      (𝓝 (∫ z, ψ z * Y z j ∂Planar.slab t))

variable {J : ℕ → ℝ × ℝ → Space} {Y : ℝ × ℝ → Space} {S A t : ℝ}

theorem identify_scalar (c : ∀ n, Continuous (J n))
    (b : ∀ᶠ n in atTop, ∀ s ∈ Icc 0 t, ∀ x, ‖J n (s,x)‖ ≤ A)
    (weak : WeakCurrent J Y S) (ht : t ∈ Ico 0 S)
    (σ : ℝ) (j : Fin 3) (m : Bounded (fun z => Y z j))
    {f : ℝ → ℝ} (cf : Continuous f)
    (v : ∀ x, Tendsto (fun n => driven σ (fun z => J n z j) (t,x)) atTop (𝓝 (f x))) :
    ∀ᵐ x : ℝ, f x = driven σ (fun z => Y z j) (t,x) := by
  have mj := (driven_meas σ m.1).comp (measurable_const (a:=t) |>.prodMk measurable_id)
  obtain ⟨D,d⟩ := driven_bound σ m t
  have li : LocallyIntegrable (fun x => driven σ (fun z => Y z j) (t,x)) volume := by
    intro x
    exact ⟨closedBall x 1,closedBall_mem_nhds _ zero_lt_one,
      IntegrableOn.of_bound measure_closedBall_lt_top mj.aestronglyMeasurable.restrict
        D (ae_of_all _ (d t ⟨ht.1,le_rfl⟩))⟩
  apply ae_eq_of_integral_contDiff_smul_eq cf.locallyIntegrable li
  intro φ cφ kφ
  simp only [smul_eq_mul]
  obtain ⟨ψ,cψ,kψ,e⟩ := ray_probe σ ht.1 (cφ.of_le (by simp)) kφ
  have cc (n : ℕ) := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp (c n)
  have u (n) : Integrable (fun z => ψ z * J n z j) (Planar.slab t) := by
    rw [Planar.slab,Measure.restrict_prod_eq_prod_univ]
    exact (cψ.continuous.mul (cc n)).integrable_of_hasCompactSupport kψ.mul_right |>.restrict
  obtain ⟨M,hM⟩ := m.2
  have w : Integrable (fun z => ψ z * Y z j) (Planar.slab t) := by
    rw [Planar.slab,Measure.restrict_prod_eq_prod_univ]
    exact ((cψ.continuous.integrable_of_hasCompactSupport kψ).mul_bdd
      m.1.aestronglyMeasurable (ae_of_all _ hM)).restrict
  have h := weak t ht j ψ cψ kψ
  rw [probe_formula σ t φ ψ e w] at h
  have l : Tendsto (fun n => ∫ x, φ x * driven σ (fun z => J n z j) (t,x)) atTop
      (𝓝 (∫ x, φ x * f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * (A*t))
      (Eventually.of_forall fun n => ?_) ?_
      ((cφ.continuous.integrable_of_hasCompactSupport kφ).norm.mul_const _)
      (ae_of_all _ fun x => (v x).const_mul _)
    · exact (cφ.continuous.measurable.mul ((driven_meas σ (cc n).measurable).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    filter_upwards [b] with n hn
    filter_upwards with x
    rw [norm_mul,driven,norm_neg]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have a := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Ioc 0 t)
      (f:=fun s => J n (s,x-σ*(t-s)) j) (by finiteness)
      (fun s hs => (PiLp.norm_apply_le _ j).trans (hn s ⟨hs.1.le,hs.2⟩ _))
    simpa only [Real.volume_real_Ioc,sub_zero,max_eq_left ht.1] using a
  apply neg_injective
  exact tendsto_nhds_unique l.neg (h.congr' (Eventually.of_forall fun n =>
    probe_formula σ t φ ψ e (u n)))

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
