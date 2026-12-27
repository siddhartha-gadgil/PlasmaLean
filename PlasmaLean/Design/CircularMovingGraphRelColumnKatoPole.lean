/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoPuncture

/-! # Removing the fixed-width errors in the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T h : ℝ} {χ U W : ℝ → Y → ℝ} {V : ℝ → Y → Y} {K : Set Y}

theorem box_pole (T : ℝ) (k : IsCompact K) :
    Integrable (fun z => 1/‖z.2.2‖) (box T K) := by
  obtain ⟨P,p⟩ := k.isBounded.subset_ball (0:Y)
  have l : K ⊆ ball (0:ℝ) P ×ˢ ball (0:Space) P := by
    intro x hx
    have a := mem_ball_zero_iff.mp (p hx)
    exact ⟨mem_ball_zero_iff.mpr ((norm_fst_le x).trans_lt a),
      mem_ball_zero_iff.mpr ((norm_snd_le x).trans_lt a)⟩
  have : IsFiniteMeasure (volume.restrict (ball (0:ℝ) P)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have a := Integrable.comp_snd (floor_integrable P) (volume.restrict (ball (0:ℝ) P))
  rw [Measure.prod_restrict,← Measure.volume_eq_prod] at a
  exact Integrable.comp_snd (IntegrableOn.mono_set a l) _

theorem box_away (T : ℝ) (K : Set Y) : ∀ᵐ z ∂box T K, 0 < ‖z.2.2‖ := by
  unfold box
  refine Measure.quasiMeasurePreserving_snd.ae (p:=fun y : Y => 0 < ‖y.2‖) ?_
  apply ae_restrict_of_ae
  rw [Measure.volume_eq_prod]
  refine Measure.quasiMeasurePreserving_snd.ae (p:=fun y : Space => 0 < ‖y‖) ?_
  simp only [norm_pos_iff]
  exact ae_iff.mpr (by simp)

theorem left_conf (c : Probe T K χ) (w : ContDiff ℝ 1 (Function.uncurry W))
    (u : Confined T U) (v : Confined T V) :
    Confined T (lhsRaw χ W U V) :=
  ((u.sub (confined w.continuous)).through continuous_abs).mul
    (((confined (dt_cont c.smooth)).add (action v c.smooth)).through continuous_neg)

theorem left_limit (c : Probe T K χ) (w : ContDiff ℝ 1 (Function.uncurry W))
    (u : Confined T U) (v : Confined T V) :
    Tendsto (fun h => ∫ t in Ioc 0 T, ∫ x, lhsRaw (puncture h χ) W U V t x)
      (𝓝[>] 0) (𝓝 (∫ t in Ioc 0 T, ∫ x, lhsRaw χ W U V t x)) := by
  have k := c.compact
  have f := left_conf c w u v
  obtain ⟨C,m,a⟩ := Radial.bound
  have t := ((((u.sub (confined w.continuous)).through continuous_abs).mul
    (confined c.smooth.continuous)).mul
    (v.through (show Continuous (fun x => 2*C*‖x‖) by fun_prop))).through continuous_abs
  obtain ⟨M,_,b⟩ := t.bound k
  have l := (box_pole T k).bdd_mul (t.meas.aestronglyMeasurable (μ:=box T K))
    ((box_mem T k).mono fun z hz => b _ hz.1 _ hz.2)
  have ff (h : ℝ) (p : 0 < h) := left_conf (punctured c p) w u v
  have d (h : ℝ) (p : 0 < h) : (∫ z, lhsRaw (puncture h χ) W U V z.1 z.2 ∂box T K) =
      ∫ t in Ioc 0 T, ∫ x, lhsRaw (puncture h χ) W U V t x :=
    box_off k (ff h p) fun t x l => by
      have q := (punctured c p).zero t x (fun g => l g.1)
      simp [lhsRaw,acting,q]
  rw [← box_off k f (fun t x l => by simp [lhsRaw,acting,c.zero t x l])]
  refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun h p => d h p) ?_
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ ((box_int k f).abs.add l) ?_
  · filter_upwards [eventually_mem_nhdsWithin] with h p
    exact (ff h p).meas.aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with h p
    filter_upwards with z
    obtain ⟨t,x⟩ := z
    simp only [Pi.add_apply,Function.uncurry,lhsRaw,acting,Real.norm_eq_abs,
      punctured_deriv c p]
    have j : Radial.rad h x ∈ Icc (0:ℝ) 1 := Radial.range_scaled _ _
    have y := angular_dom m a p x (V t x)
    simp only [abs_mul,abs_abs,abs_neg]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)).trans
    rw [mul_add]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr j.2)]
      exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ j.1)
    rw [abs_mul,abs_norm,abs_of_nonneg m,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y (abs_nonneg _))
      (abs_nonneg _)).trans_eq
    ring
  filter_upwards [box_away T K] with z hz
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hz))] with h p j
  have y := Radial.far (y:=z.2) (show 0 < h from p) (by
    change h < _ at j; linarith)
  simp [lhsRaw,acting,punctured_deriv c p,y.eq_of_nhds,y.fderiv_eq]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
