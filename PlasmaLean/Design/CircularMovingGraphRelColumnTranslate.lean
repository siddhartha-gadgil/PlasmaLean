/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import PlasmaLean.Design.CircularMovingGraphRelColumnModulusProduct

/-! # Time-preserving translations of a phase density in L¹ and L² -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Translate

local instance : (volume : Measure Y).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

local instance : (volume : Measure (ℝ × Y)).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Y)).IsAddHaarMeasure
  infer_instance

variable {F : ℝ × Y → ℝ} {n : ℕ} {K : Set (ℝ × Y)} {η : ℝ}

/-- The convolution acts only on normal position and momentum. -/
def shift (z : ℝ × Y) (u : Y) : ℝ × Y := (z.1,z.2-u)

theorem shift_eq (z : ℝ × Y) (u : Y) : shift z u = z + (0,-u) := by
  ext <;> simp [shift,sub_eq_add_neg]

theorem shift_dist (z : ℝ × Y) (u : Y) : dist (shift z u) z = ‖u‖ := by
  rw [shift_eq,dist_eq_norm,add_sub_cancel_left,Prod.norm_def,norm_zero,norm_neg,
    max_eq_right (norm_nonneg _)]

theorem shift_preserving (u : Y) :
    MeasurePreserving (fun z => shift z u) volume volume := by
  simp_rw [shift_eq]
  exact measurePreserving_add_right _ _

theorem shift_cont : Continuous (Function.uncurry shift) := by
  unfold Function.uncurry shift
  fun_prop

/-- The local translation increment to be tested against the shrinking kernel. -/
def increment (n : ℕ) (F : ℝ × Y → ℝ) (z : ℝ × Y) (u : Y) : ℝ :=
  |F (shift z u) - F z| ^ n

theorem increment_nonneg (n : ℕ) (F : ℝ × Y → ℝ) (z : ℝ × Y) (u : Y) :
    0 ≤ increment n F z u := pow_nonneg (abs_nonneg _) _

theorem increment_meas (n : ℕ) (m : Measurable F) :
    Measurable (Function.uncurry (increment n F)) := by
  unfold Function.uncurry increment
  simp only [← Real.norm_eq_abs]
  exact ((m.comp shift_cont.measurable).sub (m.comp measurable_fst)).norm.pow_const n

private theorem power_eq {X : Type} [MeasurableSpace X] {μ : Measure X}
    (hn : n ≠ 0) (f : Lp ℝ n μ) :
    ‖f‖ ^ n = ∫ x, |f x| ^ n ∂μ := by
  rw [Lp.norm_def,toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal
    (Nat.cast_ne_zero.mpr hn) (ENNReal.natCast_ne_top n) (Lp.aestronglyMeasurable _),
    ENNReal.toReal_natCast,← Real.rpow_natCast,← Real.rpow_mul (integral_nonneg fun _ =>
      by positivity),inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),Real.rpow_one]
  simp only [Real.rpow_natCast,Real.norm_eq_abs]

theorem integrable_global (hn : 0 < n) (i : MemLp F n volume) (u : Y) :
    Integrable (fun z => increment n F z u) := by
  simpa only [Real.norm_eq_abs,increment,Function.comp_apply,Pi.sub_apply] using
    ((i.comp_measurePreserving (shift_preserving u)).sub i).integrable_norm_pow hn.ne'

/-- Translation continuity in every positive integral power, using
the strongly continuous Lᵖ action from Tau Ceti. -/
theorem global_tendsto (hn : 0 < n) (i : MemLp F n volume) :
    Tendsto (fun u => ∫ z, increment n F z u) (𝓝 0) (𝓝 0) := by
  have : Fact (1 ≤ (n:ℝ≥0∞)) := ⟨by exact_mod_cast hn⟩
  let f := i.toLp F
  have t : Tendsto (fun u : Y => ((0,-u) : ℝ × Y)) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero,Prod.mk_zero_zero] using (show Continuous (fun u : Y => ((0,-u) : ℝ × Y)) by fun_prop).tendsto 0
  have c := Measure.tendsto_translateLp_of_tendsto (ENNReal.natCast_ne_top _)
    t (tendsto_const_nhds (x:=f))
  have l := (c.sub (tendsto_const_nhds (x:=f))).norm.pow n
  rw [sub_self,norm_zero,zero_pow hn.ne'] at l
  refine l.congr fun u => ?_
  rw [power_eq hn.ne']
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (volume.translateLp n (0,-u) f) f,
    i.coeFn_translateLp_toLp (0,-u),i.coeFn_toLp] with z a b d
  simp only [increment,shift_eq,a,Pi.sub_apply,f,b,d]

/-- A prescribed compact collar is enough for all sufficiently small
translations. No global decay of the input is needed. -/
theorem local_power (hn : 0 < n) (m : MeasurableSet K) (e : 0 < η)
    (i : MemLp F n (volume.restrict (cthickening η K))) :
    (∀ u : Y, ‖u‖ ≤ η → IntegrableOn (fun z => increment n F z u) K) ∧
    Tendsto (fun u => ∫ z in K, increment n F z u) (𝓝 0) (𝓝 0) := by
  let G := (cthickening η K).indicator F
  have gi : MemLp G n volume :=
    (memLp_indicator_iff_restrict isClosed_cthickening.measurableSet.nullMeasurableSet).mpr i
  have eq (u : Y) (hu : ‖u‖ ≤ η) : ∀ᵐ z ∂volume.restrict K,
      increment n G z u = increment n F z u := by
    filter_upwards [ae_restrict_mem m] with z hz
    have a := mem_cthickening_of_dist_le (shift z u) z η K hz
      (by rw [shift_dist]; exact hu)
    have b := mem_cthickening_of_dist_le z z η K hz (by simpa using e.le)
    simp only [increment,G,indicator_of_mem a,indicator_of_mem b]
  refine ⟨fun u hu => (integrable_global hn gi u).integrableOn.congr (eq u hu),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (global_tendsto hn gi)
    (Eventually.of_forall fun _ => integral_nonneg fun _ => increment_nonneg ..)
  filter_upwards [closedBall_mem_nhds (0:Y) e] with u hu
  rw [← integral_congr_ae (eq u (mem_closedBall_zero_iff.mp hu))]
  exact setIntegral_le_integral (integrable_global hn gi u)
    (ae_of_all _ fun _ => increment_nonneg ..)

end Translate
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
