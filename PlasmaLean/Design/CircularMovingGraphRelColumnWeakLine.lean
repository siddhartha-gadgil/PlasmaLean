/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakSignal

/-! # Weak convergence on the line by fixed transverse tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open Cone

theorem line_limit {G U : ℕ → Space → ℝ} {u : ℕ → ℝ} (b : ∀ n, Bump (G n) (u n))
    (hu : Tendsto u atTop (𝓝 0)) {ψ : ℝ → ℝ} (c : Continuous ψ) (k : HasCompactSupport ψ)
    (i : ∀ n, Integrable (U n)) {A : ℝ} (p : ∀ᶠ n in atTop, ∀ᵐ y, ‖U n y‖ ≤ A)
    {V : ℝ → ℝ} (l : ∀ᵐ y : Space, ‖lateral y‖ ≤ 1 → Tendsto (fun n => U n y) atTop (𝓝 (V (y 2))))
    (mv : Planar.Line.Bounded V) {J : ℕ → ℝ → ℝ} (cj : ∀ n, Continuous (J n))
    (h : ∀ᶠ n in atTop, ∀ x : Space, ‖lateral x‖ ≤ 1 →
      J n (x 2) = ∫ y, G n (y-x) * U n y) :
    Tendsto (fun n => ∫ z, ψ z * J n z) atTop (𝓝 (∫ z, ψ z * V z)) := by
  obtain ⟨B,w⟩ := mv.2
  have e := smear_test b hu (disk_cont c) (disk_compact k) i p
    (V:=fun x => V (x 2)) (l.mono fun _ a z => a (disk_inside z))
  have iv : Integrable (fun z => ψ z * V z) :=
    (c.integrable_of_hasCompactSupport k).mul_bdd mv.1.aestronglyMeasurable (ae_of_all _ w)
  rw [disk_integral iv] at e
  apply e.congr'
  filter_upwards [h] with n hn
  have ij : Integrable (fun z => ψ z * J n z) :=
    (c.mul (cj n)).integrable_of_hasCompactSupport k.mul_right
  rw [← disk_integral ij]
  apply integral_congr_ae
  filter_upwards with x
  by_cases u : diskLift ψ x = 0
  · rw [u,zero_mul,zero_mul]
  rw [hn x (disk_inside u)]

theorem weak_of_line {S A : ℝ} {J : ℕ → ℝ × ℝ → Space} {Y : ℝ × ℝ → Space}
    (c : ∀ n, Continuous (J n)) (w : ∀ j, Planar.Line.Bounded (fun z => Y z j))
    (p : ∀ t ∈ Ico 0 S, ∀ᶠ n in atTop, ∀ s ∈ Ioc 0 t, ∀ z, ‖J n (s,z)‖ ≤ A)
    (l : ∀ᵐ s ∂volume.restrict (Ioc 0 S), ∀ j, ∀ ψ : ℝ → ℝ, Continuous ψ →
      HasCompactSupport ψ → Tendsto (fun n => ∫ z, ψ z * J n (s,z) j) atTop
        (𝓝 (∫ z, ψ z * Y (s,z) j))) :
    WeakCurrent J Y S := by
  intro t ht j ψ d k
  have ii : Integrable ψ (Planar.slab t) := by
    rw [Planar.slab,Measure.restrict_prod_eq_prod_univ]
    exact (d.continuous.integrable_of_hasCompactSupport k).restrict
  obtain ⟨M,hM⟩ := (w j).2
  have iy := ii.mul_bdd (w j).1.aestronglyMeasurable (ae_of_all _ hM)
  have ij (n) : Integrable (fun z => ψ z * J n z j) (Planar.slab t) := by
    rw [Planar.slab,Measure.restrict_prod_eq_prod_univ]
    exact (d.continuous.mul ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp (c n))).integrable_of_hasCompactSupport
      k.mul_right |>.restrict
  unfold Planar.slab at *
  rw [integral_prod _ iy]
  simp_rw [fun n => integral_prod _ (ij n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun s => ∫ z, ‖ψ (s,z)‖ * A)
    (Eventually.of_forall fun n => (ij n).integral_prod_left.aestronglyMeasurable) ?_
    (ii.norm.mul_const A).integral_prod_left ?_
  · filter_upwards [p t ht] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ii.prod_right_ae] with s hs i
    refine norm_integral_le_of_norm_le (i.norm.mul_const A) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ _).trans (hn s hs z)) (norm_nonneg _)
  filter_upwards [l.filter_mono (ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2.le) le_rfl))] with s e
  apply e j _ (d.continuous.comp (continuous_const.prodMk continuous_id))
  apply HasCompactSupport.intro (k.isCompact.image continuous_snd)
  intro z h
  by_contra a
  exact h ⟨(s,z),subset_tsupport ψ a,rfl⟩

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
