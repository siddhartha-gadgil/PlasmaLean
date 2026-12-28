/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentFluxVolume

/-! # Bounded momentum readings on total phase densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval ContDiff
namespace Conduction.Transit.Flux
open Rel.Average Rel.Kernel.Local.Reaction Pulse RelJump

variable {h b R z t T L e a : ℝ} {p x u : Space}


variable {A : Species.Momentum → ℝ} {M C : ℝ} {c : Space}

structure Bounded (A : Species.Momentum → ℝ) (C : ℝ) : Prop where
  meas : Measurable A
  bound : ∀ y, ‖A y‖ ≤ C

def reading (A : Species.Momentum → ℝ) (f : Total) (x : Space) :=
  ∫ y, f (x,y) * A y ∂Species.μ

namespace Bounded

variable (wgt : Bounded A C)

include wgt

theorem pos : 0 ≤ C := (norm_nonneg _).trans (wgt.bound (0,0))

theorem fiber_int {g : Species.Momentum → ℝ} (i : Integrable g Species.μ) :
    Integrable (fun y => g y * A y) Species.μ := i.mul_bdd wgt.meas.aestronglyMeasurable
      (ae_of_all _ wgt.bound)

theorem phase_int (f : Total) :
    Integrable (fun z : Phase => f z * A z.2) Species.ν :=
  (L1.integrable_coeFn f).mul_bdd (wgt.meas.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun _ => wgt.bound _)

theorem reading_int (f : Total) : Integrable (reading A f) :=
  (wgt.phase_int f).integral_prod_left

theorem reading_bound (f : Total) :
    (∫ x, ‖reading A f x‖) ≤ C * ‖f‖ := by
  rw [L1.norm_eq_integral_norm,← integral_const_mul]
  have j := ((L1.integrable_coeFn f).norm.const_mul C)
  rw [integral_prod _ j]
  apply integral_mono_ae (wgt.reading_int f).norm j.integral_prod_left
  filter_upwards [j.prod_right_ae] with x i
  refine norm_integral_le_of_norm_le i ?_
  filter_upwards with y
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (wgt.bound _) (norm_nonneg _)

theorem reading_sub (f g : Total) :
    reading A (f-g) =ᵐ[volume] reading A f - reading A g := by
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_sub f g),
    (wgt.phase_int f).prod_right_ae,(wgt.phase_int g).prod_right_ae] with x d i j
  rw [Pi.sub_apply,reading,reading,reading,← integral_sub i j]
  refine integral_congr_ae ?_
  filter_upwards [d] with y h
  simp only [h,Pi.sub_apply,sub_mul]

theorem patch_cont (c : Space) (K : Set Space) (η : ℝ → ℝ)
    (zero : η 0 = 0) (lip : ∀ a b, |η a - η b| ≤ |a-b|) :
    Continuous (fun f : Total => ∫ x in K, η (reading A f (x+c))) := by
  have e : Continuous η := by
    apply (show LipschitzWith 1 η from ?_).continuous
    exact LipschitzWith.of_dist_le_mul (fun a b => by simpa [Real.dist_eq] using lip a b)
  have i (f : Total) : Integrable (fun x => η (reading A f (x+c))) := by
    have h := (wgt.reading_int f).comp_add_right c
    refine h.norm.mono' (e.comp_aestronglyMeasurable h.aestronglyMeasurable) (ae_of_all _ ?_)
    intro x
    simpa only [zero,sub_zero,Real.norm_eq_abs] using lip (reading A f (x+c)) 0
  apply (show LipschitzWith ⟨C,wgt.pos⟩ _ from ?_).continuous
  refine LipschitzWith.of_dist_le_mul ?_
  intro f g
  rw [dist_eq_norm,dist_eq_norm,←integral_sub (i f).restrict (i g).restrict]
  have j := ((wgt.reading_int (f-g)).comp_add_right c).norm
  refine (norm_integral_le_of_norm_le j.restrict ?_).trans
    ((setIntegral_le_integral j (ae_of_all _ fun _ => norm_nonneg _)).trans ?_)
  · filter_upwards [ae_restrict_of_ae
      ((measurePreserving_add_right volume c).quasiMeasurePreserving.ae (wgt.reading_sub f g))]
      with x h
    simp only [h,Pi.sub_apply,Real.norm_eq_abs]
    exact lip _ _
  rw [integral_add_right_eq_self (fun x => ‖reading A (f-g) x‖)]
  exact wgt.reading_bound (f-g)

end Bounded

end Conduction.Transit.Flux
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
