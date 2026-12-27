/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelStationaryTime

/-! # Continuity of the incident loss sources under moving tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Zone

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

/-- Uniform bound on the incident weight, with both survival probabilities. -/
theorem incident_weight_bound (h : t ∈ Icc (0:ℝ) 10) (y : Space × Space) :
    ‖kernel c a.θ y * z.u t y.1 * z.v t y.2‖ ≤ 16.9 := by
  simpa only [one_mul] using z.d.pair_norm h
    (G := fun _ => (1:ℝ)) (b := 1) (fun _ => by simp) y

/-- The event integrand is absolutely integrable for a continuous momentum
test whenever the incoming momentum lies in the common ball. -/
theorem incident_integrable {p : Space × Space → Space} (mp : Measurable p)
    (supp : ∀ᵐ y ∂(law a.ht).prod (law a.ht), ‖p y‖ < momentumCap)
    (h : t ∈ Icc (0:ℝ) 10) {f : Space → ℝ} (cf : Continuous f) :
    Integrable (fun y => f (p y) * (kernel c a.θ y * z.u t y.1 * z.v t y.2))
      ((law a.ht).prod (law a.ht)) := by
  obtain ⟨C,b⟩ := (isCompact_closedBall (0:Space) momentumCap).exists_bound_of_continuousOn
    cf.continuousOn
  have i : Integrable (fun y => f (p y)) ((law a.ht).prod (law a.ht)) :=
    Integrable.of_bound (cf.measurable.comp mp).aestronglyMeasurable C
      (supp.mono fun _ hp => b _ (mem_closedBall_zero_iff.mpr hp.le))
  exact i.mul_bdd ((z.d.kernel.mul ((z.d.du t h).1.comp measurable_fst)).mul
    ((z.d.dv t h).1.comp measurable_snd)).aestronglyMeasurable
    (ae_of_all _ (z.incident_weight_bound h))

/-- Changing the test on the momentum ball changes either incoming loss
by at most a fixed multiple of its uniform change. -/
theorem moving_loss {p : Space × Space → Space} (mp : Measurable p)
    (supp : ∀ᵐ y ∂(law a.ht).prod (law a.ht), ‖p y‖ < momentumCap)
    (cont : ∀ f : Space → ℝ, Continuous f →
      ContinuousOn (fun t => -z.eventTest (fun y => f (p y)) t) (Icc 0 10)) :
    Moving (fun f t => -z.eventTest (fun y => f (p y)) t) := by
  have pos : 0 < N := by linarith only [z.density.1]
  refine moving_of_bound cont (C := 16.9 * ‖0.01 * N / 4‖) ?_ ?_
  · rw [Real.norm_of_nonneg (by positivity)]
    positivity
  intro t h f g cf cg δ pd d
  have i := z.incident_integrable mp supp h cf
  have j := z.incident_integrable mp supp h cg
  dsimp only [eventTest,spent]
  rw [neg_sub_neg,norm_sub_rev,← mul_sub,← integral_sub i j,norm_mul,
    mul_comm ‖0.01 * N / 4‖, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have b : ∀ᵐ y ∂(law a.ht).prod (law a.ht),
      ‖f (p y) * (kernel c a.θ y * z.u t y.1 * z.v t y.2) -
        g (p y) * (kernel c a.θ y * z.u t y.1 * z.v t y.2)‖ ≤ δ * 16.9 := by
    filter_upwards [supp] with y hy
    rw [← sub_mul,norm_mul]
    exact mul_le_mul (d _ hy) (z.incident_weight_bound h y) (norm_nonneg _) pd
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const b

/-- The time-varying deuteron loss test. -/
theorem moving_deuteron : Moving z.deuteronSource := by
  refine z.moving_loss (p := fun y => fuelMomentum Bosch.D a.θ y.1)
    ((fuelMomentum_measurable _ _).comp measurable_fst) ?_
    (fun f cf => (z.deuteron_equation.evolution f cf).source)
  refine Measure.quasiMeasurePreserving_fst.ae
    (draw_bound a.ht (by norm_num [Bosch.D]) Collision.masses.1 ?_)
  change Collision.D + 200 < momentumCap
  have h := Collision.masses.2.2.1.2
  unfold Collision.M at h
  unfold momentumCap
  linarith only [h,Collision.positive.2.1]

/-- The time-varying triton loss test. -/
theorem moving_triton : Moving z.tritonSource := by
  refine z.moving_loss (p := fun y => fuelMomentum Bosch.Tm a.θ y.2)
    ((fuelMomentum_measurable _ _).comp measurable_snd) ?_
    (fun f cf => (z.triton_equation.evolution f cf).source)
  refine Measure.quasiMeasurePreserving_snd.ae
    (draw_bound a.ht (by norm_num [Bosch.Tm]) Collision.masses.2.1 ?_)
  change Collision.T + 200 < momentumCap
  have h := Collision.masses.2.2.1.2
  unfold Collision.M at h
  unfold momentumCap
  linarith only [h,Collision.positive.1]

end Zone

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
