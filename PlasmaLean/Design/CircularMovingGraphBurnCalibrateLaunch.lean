/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnCalibrateIVT

/-! # Calibrated Gaussian input for the burn truncation theorem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open Fields Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

def capped (T : ℝ) (v : Space) := min (energyAt T v) 200

namespace FilterLaw
variable {c : ℝ → ℝ} {T : ℝ} (h : FilterLaw c)

def cut (ht : T ∈ Icc 15 15.01) :
    PlasmaLean.Circular.Construction.Flow.Persist.Burn.Cutoff standard (capped T) where
  c v := c (energyAt T v)
  mc := h.cont.measurable.comp (by unfold energyAt; fun_prop)
  mK := by unfold capped energyAt; fun_prop
  range v := h.range _
  full v hv := h.full _ ((min_le_iff.mp hv).resolve_right (by norm_num))
  tail := (measureReal_mono (μ:=standard) (s₁:={v | 199 < capped T v}) (s₂:={v | 199 < energyAt T v})
    (fun v hv => lt_of_lt_of_le (show 199 < capped T v from hv) (min_le_left (energyAt T v) 200))).trans
    (energy_tails ht.2 (by linarith [ht.1])).1.le

include h
theorem calibrated (off : ∀ y ≥ 200, c y = 0) :
    ∃ T : ℝ, ∃ ht : T ∈ Icc 15 15.01,
      PlasmaLean.Circular.Construction.Flow.Persist.Burn.Launch
        (h.cut ht).law (capped T) := by
  obtain ⟨T,ht,e⟩ := h.calibrate
  have pt : 0 < T := by linarith [ht.1]
  let d := h.cut ht
  have w (v : Space) : capped T v ∈ Icc (0:ℝ) 200 :=
    ⟨le_min (by unfold energyAt; positivity) (by norm_num),min_le_right _ _⟩
  refine ⟨T,ht,d.launch w ?_ ?_⟩
  · have ic : Integrable d.c standard :=
      Integrable.of_bound d.mc.aestronglyMeasurable 1 (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs,abs_of_nonneg (d.range v).1]
        exact (d.range v).2)
    have i : Integrable (fun v => d.c v*capped T v) standard :=
      Integrable.of_bound (d.mc.mul d.mK).aestronglyMeasurable 200 (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (d.range v).1 (w v).1)]
        exact (mul_le_of_le_one_left (w v).1 (d.range v).2).trans (w v).2)
    have eq : residual c T = fun v => d.c v*capped T v - d.c v*22.5 := by
      funext v
      change (energyAt T v-22.5)*c (energyAt T v) =
        c (energyAt T v)*min (energyAt T v) 200 - c (energyAt T v)*22.5
      rcases le_total (energyAt T v) 200 with b|b
      · rw [min_eq_left b]
        ring
      · rw [off _ b]
        ring
    rw [eq,integral_sub i (ic.mul_const _),integral_mul_const] at e
    rw [d.integral_law,div_eq_iff d.positive.ne',mul_comm (22.5:ℝ)]
    exact sub_eq_zero.mp e
  · have ii : Integrable (fun v => energyAt T v^2) standard := by
      by_contra a
      have b := energy_second T
      rw [integral_undef a] at b
      exact (by positivity : (0:ℝ) < 15/4*T^2).ne b
    apply (integral_mono_of_nonneg (ae_of_all _ (fun v => sq_nonneg (capped T v))) ii
      (ae_of_all _ fun v => pow_le_pow_left₀ (w v).1 (min_le_left _ _) 2)).trans
    rw [energy_second]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pt.le ht.2 _) (by norm_num)

end FilterLaw

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
