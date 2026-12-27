/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEndpointAction

/-! # Time dilation and dominated limits of stopped kinetic balances -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

namespace Endpoint

variable {T t R : ℝ} {φ a b : ℝ → ℝ → ℝ}

theorem times (p : 0 < T) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 T) ∧ ∀ n, T/2 ≤ s n ∧ s n < T := by
  obtain ⟨u,_,h,v⟩ := exists_seq_strictMono_tendsto T
  have q : T/2 < T := by linarith
  exact ⟨fun n => max (T/2) (u n),by simpa only [max_eq_right q.le] using
    ((tendsto_const_nhds (x:=T/2)).max v),fun n => ⟨le_max_left _ _,max_lt q (h n)⟩⟩

theorem partials (c : Line.Partials φ a b) (r : ℝ) :
    Line.Partials (fun s x => φ (r*s) x) (fun s x => a (r*s) x * r)
      (fun s x => b (r*s) x) := by
  have j : Continuous (fun z : ℝ × ℝ => (r*z.1,z.2)) :=
    (continuous_fst.const_mul _).prodMk continuous_snd
  refine ⟨fun s x => ⟨?_,(c.deriv _ _).2⟩,(c.ca.comp j).mul_const r,c.cb.comp j⟩
  have e := (c.deriv (r*s) x).1.comp s ((hasDerivAt_id' s).const_mul r)
  rw [mul_one] at e
  exact e

theorem scale (p : 0 < T) (ht : T/2 ≤ t) :
    0 < t ∧ 0 < T/t ∧ T/t ≤ 2 ∧ T/t*t = T := by
  have j : 0 < t := by linarith
  exact ⟨j,div_pos p j,(div_le_iff₀ j).mpr (by linarith),div_mul_cancel₀ _ j.ne'⟩

theorem time (p : 0 < T) (ht : T/2 ≤ t) {y : ℝ} (a : y ∈ Icc 0 t) :
    T/t*y ∈ Icc 0 T := by
  obtain ⟨_,h,_,e⟩ := scale p ht
  exact ⟨mul_nonneg h.le a.1,(mul_le_mul_of_nonneg_left a.2 h.le).trans_eq e⟩

theorem window (p : 0 < T) (ht : T/2 ≤ t) (k : Line.Window T φ) :
    Line.Window t (fun s x => φ (T/t*s) x) := by
  obtain ⟨R,j⟩ := k
  exact ⟨R,fun _ hs x => j _ (time p ht hs) x⟩

theorem pass {s : ℕ → ℝ} (lim : Tendsto s atTop (𝓝 T)) (le : ∀ n, s n ≤ T)
    {g : ℕ → ℝ × ℝ → ℝ} {f B : ℝ × ℝ → ℝ}
    (i : ∀ n, Integrable (g n) (Planar.slab (s n)))
    (ib : Integrable B (Planar.slab T))
    (dom : ∀ n, ∀ᵐ z ∂Planar.slab (s n), ‖g n z‖ ≤ B z)
    (l : ∀ᵐ z ∂Planar.slab T, Tendsto (fun n => g n z) atTop (𝓝 (f z))) :
    Integrable f (Planar.slab T) ∧
      Tendsto (fun n => ∫ z, g n z ∂Planar.slab (s n)) atTop (𝓝 (∫ z, f z ∂Planar.slab T)) := by
  let K (n : ℕ) := Ioc 0 (s n) ×ˢ (univ : Set ℝ)
  have k n : MeasurableSet (K n) := measurableSet_Ioc.prod MeasurableSet.univ
  have m n : (Planar.slab T).restrict (K n) = Planar.slab (s n) := by
    simp only [Planar.slab,Measure.restrict_prod_eq_prod_univ]
    exact Measure.restrict_restrict_of_subset (prod_mono (Ioc_subset_Ioc_right (le n)) le_rfl)
  let F n := (K n).indicator (g n)
  have a (n) : AEStronglyMeasurable (F n) (Planar.slab T) := by
    have j := i n
    rw [← m n] at j
    exact ((integrable_indicator_iff (k n)).mpr j).aestronglyMeasurable
  have d (n) : ∀ᵐ z ∂Planar.slab T, ‖F n z‖ ≤ ‖B z‖ := by
    have j := dom n
    rw [← m n,ae_restrict_iff' (k n)] at j
    filter_upwards [j] with z h
    by_cases y : z ∈ K n
    · rw [show F n z = _ from indicator_of_mem y _]
      exact (h y).trans (le_abs_self _)
    rw [show F n z = 0 from indicator_of_notMem y _,norm_zero]
    exact norm_nonneg _
  have v : ∀ᵐ z ∂Planar.slab T, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    filter_upwards [l,Line.slab_interior T] with z h u
    refine h.congr' ?_
    filter_upwards [lim.eventually (lt_mem_nhds u.2)] with n hn
    exact (indicator_of_mem (show z ∈ K n from ⟨⟨u.1,hn.le⟩,mem_univ _⟩) (g n)).symm
  refine ⟨ib.norm.mono' (aestronglyMeasurable_of_tendsto_ae atTop a v) ?_,?_⟩
  · filter_upwards [ae_all_iff.mpr d,v] with z h j
    exact le_of_tendsto j.norm (Eventually.of_forall h)
  apply (tendsto_integral_of_dominated_convergence _ a ib.norm d v).congr
  intro n
  unfold F
  rw [integral_indicator (k n),m n]

end Endpoint

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
