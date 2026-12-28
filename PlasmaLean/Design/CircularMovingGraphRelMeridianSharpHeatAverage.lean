/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatSpan

/-! # Control of all narrower readings by one fixed-width stock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


variable {F : Space → ℝ} {H : ℝ}

theorem leakage_nonneg (pb : 0 < b) (h : ℝ) : 0 ≤ leakage b h := by
  unfold leakage
  positivity

theorem band_estimate (j : Integrable F) (q : ∀ x, 0 ≤ F x)
    (off : ∀ x ∉ closedBall (0:Space) (R+1), F x = 0) (pb : 0 < b) (ph : 0 < h) (z : ℝ) :
    (∫ w in band z h, sample F b w) ≤
      cost * (∫ x in patch (R+1) z h, F x) + h * leakage b h * (∫ x, F x) := by
  have k := band_joint j pb z h
  have m := (patch_compact (R+1) z h).measurableSet
  unfold sample
  rw [integral_integral_swap k,←integral_indicator m,
    ←integral_const_mul,←integral_const_mul,←integral_add
      ((j.indicator m).const_mul _) (j.const_mul _)]
  apply integral_mono k.integral_prod_right (((j.indicator m).const_mul _).add (j.const_mul _))
  intro x
  simp only [Function.uncurry,Pi.add_apply]
  rw [integral_const_mul]
  by_cases u : x ∈ patch (R+1) z h
  · rw [indicator_of_mem u]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (mul_nonneg ph.le (leakage_nonneg pb h)) (q x))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (bell_covered pb _ _ _) (q x)
  rw [indicator_of_notMem u,mul_zero,zero_add]
  by_cases e : x ∈ closedBall (0:Space) (R+1)
  · have h₀ : h ≤ |x 1-z| := le_of_not_ge (fun l => u ⟨e,l⟩)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (bell_far pb ph h₀) (q x)
  simp [off x e]

theorem choose_width (ph : 0 < h) (pK : 0 ≤ K) :
    ∃ u > (0:ℝ), ∀ b ∈ Ioc (0:ℝ) u, leakage b h * K ≤ 1 := by
  let u := (h/2)^2 / (4*(K+1))
  have pu : 0 < u := by unfold u; positivity
  refine ⟨u,pu,?_⟩
  intro b hb
  have s := (le_div_iff₀ (by positivity : 0 < 4*(K+1))).mp hb.2
  rw [leakage,div_mul_eq_mul_div]
  exact (div_le_one (by positivity)).mpr (by nlinarith [hb.1])

theorem sample_upper (j : Integrable F) (q : ∀ x, 0 ≤ F x)
    (off : ∀ x ∉ closedBall (0:Space) (R+1), F x = 0)
    (pb : 0 < b) (ph : 0 < h) (ctrl : Controlled R h (sample F b))
    (tail : leakage b h * (∫ x, F x) ≤ 1)
    (broad : (∫ x in patch (R+1) z h, F x) ≤ h * H) :
    sample F b z ≤ 8*sheetArea R*cost + |H| * cost + 4 := by
  have e := mul_nonneg (abs_nonneg H) cost_nonneg
  have d := mul_nonneg (sheetArea_nonneg R) cost_nonneg
  rcases ctrl z with l|l
  · linarith
  have m := band_estimate j q off pb ph z
  have c : IntegrableOn (fun _ => sample F b z - 2) (band z h) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have u : (∫ _ in band z h, sample F b z - 2) ≤ ∫ w in band z h, sample F b w := by
    refine integral_mono_ae c (band_joint j pb z h).integral_prod_left ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (band z h) from measurableSet_Icc)] with w hw
    exact sub_le_iff_le_add.mpr (l w ((band_close hw).trans (by linarith)))
  rw [setIntegral_const,smul_eq_mul,band_volume z ph] at u
  have r := (mul_le_mul_of_nonneg_left (broad.trans (mul_le_mul_of_nonneg_left
    (le_abs_self H) ph.le)) cost_nonneg)
  have p : sample F b z - 2 ≤ |H| * cost + 1 := by
    apply (mul_le_mul_iff_right₀ ph).mp
    linarith [mul_le_mul_of_nonneg_left tail ph.le]
  linarith


end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
