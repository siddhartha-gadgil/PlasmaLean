/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularNewtonDecay

/-! # Summable corrections on the common domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

theorem uniform_steps {ι E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    {u : ℕ → ℝ} {f : ℕ → ι → E} {s : Set ι}
    (su : Summable u) (step : ∀ n, ∀ x ∈ s, dist (f n x) (f (n+1) x) ≤ u n) :
    ∃ g, TendstoUniformlyOn f g atTop s ∧ ∀ x ∈ s, dist (f 0 x) (g x) ≤ ∑' n, u n := by
  classical
  let g := fun x => limUnder atTop (fun n => f n x)
  have lim (x) (hx : x ∈ s) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    obtain ⟨v,h⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable u (fun n => step n x hx) su)
    simpa only [g,h.limUnder_eq] using h
  have bd (n : ℕ) (x) (hx : x ∈ s) : dist (f n x) (g x) ≤ ∑' k, u (k+n) := by
    simpa only [Nat.add_comm n] using dist_le_tsum_of_dist_le_of_tendsto u
      (fun i => step i x hx) su (lim x hx) n
  refine ⟨g,Metric.tendstoUniformlyOn_iff.mpr ?_,fun x hx => by simpa using bd 0 x hx⟩
  intro ε he
  filter_upwards [(tendsto_sum_nat_add u).eventually (gt_mem_nhds he)] with n small
  intro x hx
  rw [dist_comm]
  exact (bd n x hx).trans_lt small

abbrev Label := ℝ × ℝ → ℝ

structure Converges (f : ℕ → Label) (g : Label) : Prop where
  smooth : ContDiff ℝ 1 g
  point : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))
  slope : ∀ x v, Tendsto (fun n => fderiv ℝ (f n) x v) atTop (𝓝 (fderiv ℝ g x v))

theorem label_limit {f : ℕ → Label} {u : ℕ → ℝ}
    (su : Summable u) (cf : ∀ n, ContDiff ℝ 1 (f n))
    (point : ∀ z, Summable fun n => dist (f n z) (f (n+1) z))
    (step : ∀ n z, dist (fderiv ℝ (f n) z) (fderiv ℝ (f (n+1)) z) ≤ u n) :
    ∃ g, Converges f g ∧ ∀ z, dist (fderiv ℝ (f 0) z) (fderiv ℝ g z) ≤ ∑' n, u n := by
  choose g tg using fun z => cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (point z))
  obtain ⟨D,tD,bd⟩ := uniform_steps (f := fun n => fderiv ℝ (f n)) (s := univ) su
    (fun n z _ => step n z)
  have tu := tendstoUniformlyOn_univ.mp tD
  have der := hasFDerivAt_of_tendstoUniformly tu
    (fun n z => ((cf n).differentiable one_ne_zero z).hasFDerivAt) tg
  have eq : fderiv ℝ g = D := funext fun z => (der z).fderiv
  refine ⟨g,⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (der x).differentiableAt,?_⟩,tg,?_⟩,?_⟩
  · rw [eq]
    exact tu.continuous (Eventually.of_forall fun n =>
      (contDiff_one_iff_fderiv.mp (cf n)).2).frequently
  · intro x v
    rw [eq]
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.tendsto.comp (tu.tendsto_at x)
  · rw [eq]
    exact fun z => bd z (mem_univ _)

end PlasmaLean.Circular.CoilControl.Newton
