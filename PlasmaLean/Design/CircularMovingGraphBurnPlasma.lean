/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnElectron
public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateSmooth
import TauCeti.MeasureTheory.Integral.NormRpow

/-! # Calibrating the three electron profiles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real Metric
open scoped ContDiff

namespace Plasma

/-- Smooth electron-energy cutoff, one through 100 keV and zero from 120 keV. -/
def cut (E : ℝ) := smoothTransition ((120-E)/20)

theorem cut_full {E : ℝ} (h : E ≤ 100) : cut E = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem cut_off {E : ℝ} (h : 120 ≤ E) : cut E = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- Unnormalized classical Maxwellian with inverse temperature b. -/
def raw (a b : ℝ) (v : Space) :=
  Real.exp (-b * energyAt a v) * cut (energyAt a v)

variable {a b m : ℝ}

theorem smooth (a b : ℝ) : ContDiff ℝ ∞ (raw a b) := by
  have h : ContDiff ℝ ∞ (energyAt a) := contDiff_const.mul (contDiff_norm_sq ℝ)
  exact (contDiff_const.mul h).exp.mul (smoothTransition.contDiff.comp
    ((contDiff_const.sub h).div_const _))

theorem compact (pa : 0 < a) (b : ℝ) : HasCompactSupport (raw a b) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Space) √(120/a))
  intro v hv
  rw [mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (by positivity)]
  rw [le_div_iff₀ pa]
  by_contra! h
  exact hv (by rw [raw, cut_off (by unfold energyAt; linarith), mul_zero])

theorem nonneg (a b : ℝ) (v : Space) : 0 ≤ raw a b v :=
  mul_nonneg (Real.exp_pos _).le (smoothTransition.nonneg _)

theorem mass_pos (pa : 0 < a) (b : ℝ) : 0 < ∫ v, raw a b v := by
  apply (smooth a b).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (compact pa b) (nonneg a b) (x := 0)
  simp [raw, energyAt, cut_full (by norm_num : (0:ℝ) ≤ 100)]

private def score (a m b : ℝ) (v : Space) := (energyAt a v - m)*raw a b v

private theorem isc (pa : 0 < a) (m b : ℝ) : Integrable (score a m b) := by
  have c := (smooth a b).continuous
  exact (show Continuous (score a m b) by unfold score energyAt; fun_prop
    ).integrable_of_hasCompactSupport ((compact pa b).mul_left)

private theorem uniform (pa : 0 < a) (hm : m ≤ 40) :
    0 < ∫ v, score a m 0 v := by
  let r := √(100/a)
  have pr : 0 < r := by unfold r; positivity
  let D := ball (0:Space) r
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  have ballInt (s : ℝ) (ps : 0 ≤ s) := TauCeti.integral_norm_rpow_ball
    (mu := (volume : Measure Space)) (s := s) (by rw [dim]; norm_num; linarith) pr.le
  have u := ballInt 0 le_rfl
  have j := ballInt 2 (by norm_num)
  norm_num [dim, Real.rpow_two] at u j
  have p : 0 < volume.real (ball (0:Space) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have eq : a*r^2 = 100 := by
    unfold r
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ pa.ne']
  have iu : IntegrableOn (fun v => energyAt a v - m) D :=
    (show Continuous (fun v => energyAt a v - m) by unfold energyAt; fun_prop
      ).continuousOn.integrableOn_compact (isCompact_closedBall (0:Space) r) |>.mono_set
        ball_subset_closedBall
  have ij : IntegrableOn (energyAt a) D :=
    (show Continuous (energyAt a) by unfold energyAt; fun_prop
      ).continuousOn.integrableOn_compact (isCompact_closedBall (0:Space) r) |>.mono_set
        ball_subset_closedBall
  have ic : IntegrableOn (fun _ : Space => m) D := integrableOn_const measure_ball_lt_top.ne
  have low : 0 < ∫ v in D, energyAt a v - m := by
    rw [integral_sub ij ic, setIntegral_const, smul_eq_mul]
    unfold energyAt D
    rw [integral_const_mul, j, u]
    linarith only [mul_pos (sub_pos.mpr (show m < 60 by linarith)) (mul_pos p (pow_pos pr 3)),
      congrArg (fun z => z * volume.real (ball (0:Space) 1) * r^3) eq]
  rw [← integral_indicator measurableSet_ball] at low
  refine low.trans_le (integral_mono (iu.integrable_indicator measurableSet_ball) (isc pa m 0) ?_)
  intro v
  by_cases hv : v ∈ D
  · rw [indicator_of_mem hv, score, raw, cut_full]
    · simp
    rw [mem_ball,dist_zero_right] at hv
    unfold energyAt
    nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv (norm_nonneg _) (by norm_num : 2 ≠ 0)) pa]
  · rw [indicator_of_notMem hv, score]
    apply mul_nonneg _ (nonneg _ _ _)
    rw [mem_ball,dist_zero_right,not_lt] at hv
    unfold energyAt
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pr.le hv 2) pa.le]

private theorem cold (pa : 0 < a) (hm : m ∈ Icc 10 40) :
    (∫ v, score a m 1 v) < 0 := by
  have i : Integrable (gasMax a) := by
    by_contra h
    have q := gasMax_mass pa
    rw [integral_undef h] at q
    norm_num at q
  have j : Integrable (fun v => ‖v‖^2 * gasMax a v) := by
    by_contra h
    have q := gasMax_energy pa
    rw [integral_undef h] at q
    exact (by positivity : 0 < 3/(2*a)).ne q
  let f := fun v => a * (‖v‖^2 * gasMax a v) - m * gasMax a v
  have h : Integrable f := (j.const_mul a).sub (i.const_mul m)
  have z := gasZ_pos pa
  have l : (∫ v, gasZ a * f v) < 0 := by
    rw [integral_const_mul]
    apply mul_neg_of_pos_of_neg z
    unfold f
    rw [integral_sub (j.const_mul _) (i.const_mul _), integral_const_mul,
      integral_const_mul,gasMax_mass pa,gasMax_energy pa]
    rw [show a*(3/(2*a)) = 3/2 by field_simp]
    linarith [hm.1]
  refine lt_of_le_of_lt (integral_mono (isc pa _ _) (h.const_mul _) ?_) l
  intro v
  have eq : gasZ a * f v = (energyAt a v - m)*Real.exp (-1 * energyAt a v) := by
    unfold f gasMax energyAt
    rw [show -1*(a*‖v‖^2) = -a*‖v‖^2 by ring]
    field_simp
  change score a m 1 v ≤ gasZ a * f v
  rw [eq,score,raw,← mul_assoc]
  by_cases lo : energyAt a v ≤ 100
  · rw [cut_full lo,mul_one]
  exact mul_le_of_le_one_right (mul_nonneg (by linarith [hm.2]) (Real.exp_pos _).le)
    (smoothTransition.le_one _)

private theorem score_cont (pa : 0 < a) (m : ℝ) :
    ContinuousOn (fun b => ∫ v, score a m b v) (Icc 0 1) := by
  apply continuousOn_of_dominated (F := score a m)
    (fun b _ => (isc pa m b).aestronglyMeasurable) _ (isc pa m 0).norm
  · exact ae_of_all _ fun v => (show Continuous (fun b => score a m b v) by
      unfold score raw; fun_prop).continuousOn
  intro b hb
  filter_upwards with v
  simp only [score, raw, neg_zero, zero_mul, Real.exp_zero, one_mul, norm_mul,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.1)
      (by unfold energyAt; positivity)))) (abs_nonneg _)

open PlasmaLean.Circular.Construction.Flow.Persist.Burn.Electron

/-- Normalized electron velocity law. Here a is the kinetic energy coefficient
in keV per squared unit of speed, and b is inverse temperature in inverse keV. -/
def density (a b : ℝ) (v : Space) := raw a b v / ∫ w, raw a b w

theorem density_smooth (a b : ℝ) : ContDiff ℝ ∞ (density a b) := (smooth a b).div_const _

theorem density_compact (pa : 0 < a) (b : ℝ) : HasCompactSupport (density a b) := by
  unfold density
  simp only [div_eq_mul_inv]
  exact (compact pa b).mul_right

theorem density_off {v : Space} (h : 120 ≤ energyAt a v) (b : ℝ) : density a b v = 0 := by
  rw [density, raw, cut_off h, mul_zero, zero_div]

theorem calibrate (pa : 0 < a) (hm : m ∈ Icc 10 40) :
    ∃ b ∈ Ioo (0:ℝ) 1, Profile volume (energyAt a) (density a b) m := by
  have l := cold pa hm
  have h := uniform pa hm.2
  obtain ⟨b,hb,r⟩ := intermediate_value_Icc' zero_le_one (score_cont pa m)
    (show (0:ℝ) ∈ Icc _ _ from ⟨l.le,h.le⟩)
  change (∫ v, score a m b v) = 0 at r
  have p := mass_pos pa b
  refine ⟨b, ⟨hb.1.lt_of_ne ?_, hb.2.lt_of_ne ?_⟩,
    fun v => div_nonneg (nonneg _ _ _) p.le, ?_, ?_⟩
  · rintro rfl
    exact h.ne r.symm
  · rintro rfl
    exact l.ne r
  · unfold density
    rw [integral_div, div_self p.ne']
  · have i := (smooth a b).continuous.integrable_of_hasCompactSupport (μ := volume) (compact pa b)
    have ie : Integrable (fun v => energyAt a v * raw a b v) :=
      (show Continuous (fun v => energyAt a v * raw a b v) from
        (show Continuous (energyAt a) by unfold energyAt; fun_prop).mul (smooth a b).continuous
        ).integrable_of_hasCompactSupport (compact pa b).mul_left
    simp only [score,sub_mul] at r
    rw [integral_sub ie (i.const_mul _), integral_const_mul] at r
    simp only [density,← mul_div_assoc,integral_div]
    exact (div_eq_iff p.ne').mpr (sub_eq_zero.mp r)

end Plasma
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn

namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn

open Fields Set MeasureTheory Bath.Burn

/-- All three launch profiles are realized by smooth truncated Maxwellians
with a common cutoff. No prescribed electron profiles remain as inputs. -/
theorem Cell.plasma_electrons {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}
    {K : X → ℝ} {J : Y → ℝ} {H : X × Y → ℝ} {x : ℝ → State}
    (cell : Cell μ ν q S k u v K J H x) {a : ℝ} (pa : 0 < a) :
    ∃ i ∈ Ioo (0:ℝ) 1, ∃ h ∈ Ioo (0:ℝ) 1, ∃ c ∈ Ioo (0:ℝ) 1,
      Electron.Profile volume (energyAt a) (Plasma.density a i) 22.5 ∧
      Electron.Profile volume (energyAt a) (Plasma.density a h) 40 ∧
      Electron.Profile volume (energyAt a) (Plasma.density a c) 10 ∧
      ∃ w g, Electron.Realizes volume (energyAt a) (Plasma.density a i)
        (Plasma.density a h) (Plasma.density a c) x S w g := by
  obtain ⟨i,pi,init⟩ := Plasma.calibrate pa (m := 22.5) (by constructor <;> norm_num)
  obtain ⟨h,ph,hot⟩ := Plasma.calibrate pa (m := 40) (by constructor <;> norm_num)
  obtain ⟨c,pc,cold⟩ := Plasma.calibrate pa (m := 10) (by constructor <;> norm_num)
  exact ⟨i,pi,h,ph,c,pc,init,hot,cold,cell.electrons init hot cold⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
