/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphPlanarMode

/-! # Weak Maxwell transport of the actual driven characteristic modes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Planar
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric
namespace Line

variable {T σ : ℝ} {J : ℝ × ℝ → ℝ}

theorem driven_weak (σ : ℝ) (p : 0 ≤ T) (j : Bounded J) :
    WeakTransport T σ J (fun x => driven σ J (T,x)) := by
  intro φ c k w
  have r := partials_of_test c
  have l := Window.integrable (show Window T φ from k) c.continuous
  obtain ⟨C,d⟩ := j.2
  have i : Integrable (fun z => J z * φ z.1 z.2) (slab T) :=
    l.bdd_mul j.1.aestronglyMeasurable (c:=C) (ae_of_all _ d)
  rw [by_rays i σ,← integral_neg,← integral_add_right_eq_self
    (μ:=volume) (fun x => φ T x * driven σ J (T,x)) (σ*T)]
  apply integral_congr_ae
  filter_upwards with x
  rw [driven_on σ x J p,intervalIntegral.integral_of_le p,mul_neg,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [r.constant w x T t,mul_comm]

theorem driven_local (σ : ℝ) (p : 0 ≤ T) (j : Bounded J) :
    LocallyIntegrable (fun x => driven σ J (T,x)) volume := by
  obtain ⟨D,d⟩ := driven_bound σ j T
  refine (locallyIntegrable_const D).mono
    ((driven_meas σ j.1).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
  exact (d T ⟨p,le_rfl⟩ x).trans (le_abs_self _)

/-- Any scalar launch and forcing can be used with the same dual transport
test. The forcing may be merely bounded measurable. -/
theorem actual_wave {α : Type*} [MeasurableSpace α] {s : Sources α} {i : Fin 3}
    {R : ℝ → ℝ} (p : 0 ≤ T) (j : Bounded J) (e : s.current i = J)
    (h : ∀ x, R x = driven σ J (T,x)) : s.Wave T σ i R := by
  rw [Sources.Wave,e,funext h]
  exact ⟨driven_local σ p j,driven_weak σ p j⟩

end Line

namespace Kinetic
open Bath.Burn.Rel.Flight.Species
variable {g : Fin 6 → ℝ × ℝ → Space → ℝ} {C T σ : ℝ}

theorem PhaseBox.bounded (b : PhaseBox C g) (e L : ℝ) (i : Fin 3) :
    Line.Bounded (fun z => readE (flow e L g z) i) := by
  refine ⟨((PiLp.continuous_apply 2 _ i).comp readE.continuous).measurable.comp
    (b.flow_meas e L),‖readE‖ * (C * ‖charges e‖ *
      Bath.Burn.Rel.Flight.Species.μ.real (Bath.Burn.Rel.Kernel.Local.Reaction.allSlots L)),?_⟩
  intro z
  exact (PiLp.norm_apply_le _ _).trans ((readE.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (b.flow_bound e L z) (norm_nonneg _)))

theorem PhaseBox.wave {i : Fin 3} {R : ℝ → ℝ} {e L : ℝ} (b : PhaseBox C g)
    (p : 0 ≤ T) (h : ∀ x, R x = Line.driven σ (fun z => readE (flow e L g z) i) (T,x)) :
    wave e L g T σ i R := by
  rw [Kinetic.wave,funext h]
  exact ⟨Line.driven_local σ p (b.bounded _ _ _),Line.driven_weak σ p (b.bounded _ _ _)⟩

end Kinetic
end PlasmaLean.Circular.Construction.Flow.Persist.Planar
