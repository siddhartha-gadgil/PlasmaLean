/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentSlide

/-! # Translation derivative of the current integrated along a null ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column

open Mild.Pulse
open Average (V V_smooth)

variable {m q : Fin 6 → ℝ} {σ t T : ℝ} {j : Fin 3} {χ : Space → ℝ} {f : ℝ → Total}

theorem line_derivative (pm : ∀ i, 0 < m i) (sf : Supported T f) (cf : Continuous f)
    (c : ContDiff ℝ 1 χ) (k : HasCompactSupport χ) (ht : t ∈ Icc 0 T) (z : ℝ) :
    HasDerivAt (fun y => ∫ s in (0:ℝ)..t, Pulse.moment (lineW m q σ j t (slideχ χ y)) s (f s))
      (∫ s in (0:ℝ)..t, Pulse.moment (gradientW m q σ j t (slideχ χ z)) s (f s)) z := by
  obtain ⟨C,b⟩ := slide_bound (q:=q) (σ:=σ) (j:=j) (t:=t) pm c k
  let F := fun y => lineW m q σ j t (slideχ χ y)
  let G := fun y => gradientW m q σ j t (slideχ χ y)
  have cl (y) (i) : Continuous (F y i) := line_cont pm (slide_smooth c y) i
  have cg (y) (i) : Continuous (G y i) := gradient_cont pm (slide_smooth c y) i
  have i₁ (y) := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
    (sf.integrable cf (cl y) ht)
  have i₂ (y) := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
    (sf.integrable cf (cg y) ht)
  have i₃ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
    ((cf.norm.mul (continuous_const (y:=C))).intervalIntegrable (μ:=volume) 0 t)
  obtain ⟨K,cp,supp⟩ := sf
  simp only [intervalIntegral.integral_of_le ht.1]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s => Pulse.moment (F y) s (f s))
    (F' := fun y s => Pulse.moment (G y) s (f s)) univ_mem
    (Eventually.of_forall fun y => (i₁ y).aestronglyMeasurable) (i₁ z)
    (i₂ z).aestronglyMeasurable ?_ i₃ ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs y _
    rw [Pi.mul_apply,Pulse.moment,L1.norm_eq_integral_norm,← integral_mul_const]
    apply norm_integral_le_of_norm_le ((L1.integrable_coeFn (f s)).norm.mul_const C)
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (b y _ _) (norm_nonneg _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs y _
  have off := supp s ⟨hs.1.le,hs.2.trans ht.2⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r x => f s x * eval (F r) s x) (F' := fun r x => f s x * eval (G r) s x)
    univ_mem (Eventually.of_forall fun r => (moment_int (cl r) cp off).aestronglyMeasurable)
    (moment_int (cl y) cp off) (moment_int (cg y) cp off).aestronglyMeasurable ?_
    ((L1.integrable_coeFn (f s)).norm.mul_const C) ?_).2
  · filter_upwards with x r _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (b r _ _) (norm_nonneg _)
  filter_upwards with x r _
  exact (line_point c r x.2.1 (s,x.1,x.2.2)).const_mul (f s x)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
