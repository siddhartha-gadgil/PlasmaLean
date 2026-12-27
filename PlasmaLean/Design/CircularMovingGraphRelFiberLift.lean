/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PlasmaLean.Design.CircularMovingGraphRelFiberCurry

/-! # Momentum fibers of the six-species phase density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open Burn.Rel.Flight Burn.Rel.Flight.Species
open scoped ENNReal RealInnerProductSpace NNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {G : ℝ → Fiber p → Fiber p} {K : ℝ≥0}
    (c : Continuous (fun z : ℝ × Fiber p => G z.1 z.2))
    (l : ∀ t, LipschitzWith K (G t)) (z : ∀ t, G t 0 = 0)
include c hp

theorem time_cont (u : Bundle p) : Continuous (fun t => (l t).compLp (z t) u) := by
  rw [continuous_iff_continuousAt]
  intro t
  let d (s : ℝ) (x : Space) := G s (u x) - G t (u x)
  have m (s : ℝ) : StronglyMeasurable (d s) :=
    ((l s).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)).sub
      ((l t).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u))
  have a : MemLp (fun x => (2 * (K : ℝ)) • u x) p volume :=
    (Lp.memLp u).const_smul (2 * (K : ℝ))
  have r := ((memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp a.aestronglyMeasurable).mp a).ne
  have b (s : ℝ) (x : Space) :
      ‖d s x‖ₑ ^ p.toReal ≤ ‖(2 * (K : ℝ)) • u x‖ₑ ^ p.toReal := by
    refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
    rw [eNorm_le_iff_norm_le,norm_smul,Real.norm_of_nonneg (by positivity)]
    have k (w : ℝ) : ‖G w (u x)‖ ≤ K * ‖u x‖ := by
      simpa only [z,sub_zero] using (l w).norm_sub_le (u x) 0
    exact (norm_sub_le _ _).trans ((add_le_add (k s) (k t)).trans_eq (by ring))
  have pos := ENNReal.toReal_pos (nz p) hp
  have lim : Tendsto (fun s => ∫⁻ x : Space, ‖d s x‖ₑ ^ p.toReal) (𝓝 t) (𝓝 0) := by
    have j (x : Space) : Tendsto (fun s => ‖d s x‖ₑ ^ p.toReal) (𝓝 t) (𝓝 0) := by
      have e : Continuous (fun s => d s x) :=
        (c.comp (continuous_id.prodMk continuous_const)).sub continuous_const
      have f := (ENNReal.continuous_rpow_const (y := p.toReal)).comp e.eNorm
      simpa [Function.comp_def,d,ENNReal.zero_rpow_of_pos pos] using f.tendsto t
    simpa using tendsto_lintegral_filter_of_dominated_convergence
      (f := fun _ => 0) (F := fun s x => ‖d s x‖ₑ ^ p.toReal) _
      (Eventually.of_forall fun s => (m s).eNorm.pow_const _)
      (Eventually.of_forall fun s => ae_of_all _ (b s)) r (ae_of_all _ j)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have q := (ENNReal.continuous_rpow_const (y := 1/p.toReal)).continuousAt.tendsto.comp lim
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] at q
  have v := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp q
  rw [ENNReal.toReal_zero] at v
  refine v.congr' ?_
  filter_upwards with s
  rw [dist_edist,Lp.edist_def,eLpNorm_congr_ae
    (((l s).coeFn_compLp (z s) u).sub ((l t).coeFn_compLp (z t) u))]
  exact congrArg ENNReal.toReal (eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) hp
    (m s).aestronglyMeasurable).symm

theorem joint : Continuous (fun y : ℝ × Bundle p => (l y.1).compLp (z y.1) y.2) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have a := (((time_cont hp c l z y.2).comp (continuous_fst (X := ℝ) (Y := Bundle p))).dist
    (continuous_const (y := (l y.1).compLp (z y.1) y.2)))
  have d : Continuous (fun v : ℝ × Bundle p => (K : ℝ) * dist v.2 y.2 +
      dist ((l v.1).compLp (z v.1) y.2) ((l y.1).compLp (z y.1) y.2)) :=
    (continuous_const.mul (continuous_snd.dist continuous_const)).add a
  have b := d.tendsto y
  simp only [dist_self,mul_zero,add_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b (fun _ => dist_nonneg)
    (fun v => (dist_triangle _ ((l v.1).compLp (z v.1) y.2) _).trans ?_)
  exact add_le_add_left (((l v.1).lipschitzWith_compLp (z v.1)).dist_le_mul v.2 y.2) _



def lift (hp : p ≠ ∞) (_c : Continuous (fun y : ℝ × Fiber p => G y.1 y.2))
    (l : ∀ t, LipschitzWith K (G t)) (z : ∀ t, G t 0 = 0)
    (t : ℝ) (u : Global p) : Global p :=
  (curry hp).symm ((l t).compLp (z t) (curry hp u))

theorem lift_lip (t : ℝ) : LipschitzWith K (lift hp c l z t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold lift
  rw [(curry hp).symm.isometry.dist_eq]
  simpa only [(curry hp).isometry.dist_eq] using
    ((l t).lipschitzWith_compLp (z t)).dist_le_mul (curry hp x) (curry hp y)

theorem lift_gain (T : ℝ) : Gain (lift hp c l z) K T :=
  ⟨(curry hp).symm.continuous.comp ((joint hp c l z).comp
    (continuous_fst.prodMk ((curry hp).continuous.comp continuous_snd))),
    fun t _ => lift_lip hp c l z t⟩

theorem lift_ae (t : ℝ) (u : Global p) :
    ∀ᵐ x : Space, ⇑(G t (curry hp u x)) =ᵐ[Species.μ] fun y => lift hp c l z t u (x,y) := by
  have h := curry_ae hp (lift hp c l z t u)
  unfold lift at *
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h,(l t).coeFn_compLp (z t) (curry hp u)] with x a b
  rw [b] at a
  exact a

end PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
