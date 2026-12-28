/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarMeterPair

/-! # Recovering the angular representative from measurable physical probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}

theorem Reading.interval (u : Reading T C b f g) {l h : ℝ} (lo : 0 ≤ l) (hi : h ≤ T) :
    Tendsto (fun n => ∫ t in Ioc l h, f n t) atTop (𝓝 (∫ t in Ioc l h, g t)) := by
  have sub := Ioc_subset_Ioc lo hi
  have j : IntegrableOn g (Ioc 0 T) :=
    (u.continuous.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ u.limit
  intro n
  rw [← integral_sub ((u.integrable n).mono_set sub) (j.mono_set sub)]
  apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs]
  exact integral_mono_measure (Measure.restrict_mono_set _ sub)
    (.of_forall (fun _ => abs_nonneg _)) ((u.integrable n).sub j).abs

private theorem mean_right (c : ContinuousOn g (Icc 0 T)) (p : h ∈ Ioo 0 T) :
    Tendsto (fun δ => δ⁻¹ * ∫ t in Ioc h (min (h+δ) T), g t) (𝓝[>] 0) (𝓝 (g h)) := by
  have d := c.continuousAt (Icc_mem_nhds p.1 p.2)
  have m : StronglyMeasurableAtFilter g (𝓝 h) volume :=
    ⟨Icc 0 T,Icc_mem_nhds p.1 p.2,c.aestronglyMeasurable measurableSet_Icc⟩
  have k := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable g volume h h by simp) m d
  apply k.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (sub_pos.mpr p.2))] with δ hp hd
  change 0 < δ at hp
  change δ < T-h at hd
  have le : h+δ ≤ T := by linarith
  rw [min_eq_left le,smul_eq_mul,intervalIntegral.integral_same,sub_zero,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hp.le)]

variable {X : Type} [MeasurableSpace X] {A B : X → ℝ}
    {F : ℕ → X → ℝ → ℝ} {G : X → ℝ → ℝ}

theorem reading_meas (read : ∀ x, Reading T (A x) (B x) (fun n => F n x) (G x))
    (m : ∀ n, Measurable (Function.uncurry (F n))) (p : h ∈ Ioo 0 T) :
    Measurable (fun x => G x h) := by
  have j (c : ℝ) (k : c ≤ T) : Measurable (fun x => ∫ t in Ioc h c, G x t) := by
    apply measurable_of_tendsto_metrizable
      (f := fun n x => ∫ t in Ioc h c, F n x t)
    · exact fun n => (m n).stronglyMeasurable.integral_prod_right.measurable
    exact tendsto_pi_nhds.mpr fun x => (read x).interval p.1.le k
  apply measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ))
    (f := fun δ x => δ⁻¹ * ∫ t in Ioc h (min (h+δ) T), G x t)
  · exact fun _ => measurable_const.mul (j _ (min_le_right _ _))
  exact tendsto_pi_nhds.mpr fun x => mean_right (read x).continuous p

def clamped (T : ℝ) (g : ℝ → ℝ) (t : ℝ) := g (max 0 (min t T))

theorem clamped_eq (g : ℝ → ℝ) (p : h ∈ Icc 0 T) : clamped T g h = g h := by
  rw [clamped,min_eq_left p.2,max_eq_right p.1]

theorem clamped_cont (p : 0 ≤ T) (c : ContinuousOn g (Icc 0 T)) :
    Continuous (clamped T g) :=
  c.comp_continuous (by fun_prop : Continuous fun t : ℝ => max 0 (min t T))
    (fun _ => ⟨le_max_left _ _,max_le p (min_le_right _ _)⟩)

/-- Strong convergence of temporal readings on each parameter fiber
recovers the joint Borel representative, even for arbitrary choices of
the comparison columns. -/
theorem reading_joint (read : ∀ x, Reading T (A x) (B x) (fun n => F n x) (G x))
    (m : ∀ n, Measurable (Function.uncurry (F n))) (p : 0 < T) :
    Measurable (Function.uncurry fun x => clamped T (G x)) := by
  let H (t : ℝ) (x : X) := clamped T (G x) t
  have c (x : X) : Continuous (fun t => H t x) := clamped_cont p.le (read x).continuous
  have k (t : ℝ) (pt : t ∈ Ioo 0 T) : Measurable (H t) := by
    have eq : H t = fun x => G x t := funext fun _ => clamped_eq _ (Ioo_subset_Icc_self pt)
    rw [eq]
    exact reading_meas read m pt
  have y (t : ℝ) (pt : t ∈ Icc 0 T) : Measurable (H t) := by
    have ev : ∀ᶠ s in 𝓝[Ioo 0 T] t, s ∈ Ioo 0 T := self_mem_nhdsWithin
    have : NeBot (𝓝[Ioo 0 T] t) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo p.ne]; exact pt)
    apply measurable_of_tendsto_metrizable' (𝓝[Ioo 0 T] t)
      (f := fun s => if s ∈ Ioo 0 T then H s else 0)
    · intro s
      split
      · exact k _ (by assumption)
      exact measurable_const
    refine tendsto_pi_nhds.mpr fun x => ?_
    refine ((c x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [ev] with s hs
    rw [ite_eq_left hs]
  have u (t : ℝ) : Measurable (H t) := by
    have b : max 0 (min t T) ∈ Icc 0 T := ⟨le_max_left _ _,max_le p.le (min_le_right _ _)⟩
    have eq : H (max 0 (min t T)) = H t := funext fun x => clamped_eq (G x) b
    rw [← eq]
    exact y _ b
  exact (measurable_uncurry_of_continuous_of_measurable c u).comp measurable_swap

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
