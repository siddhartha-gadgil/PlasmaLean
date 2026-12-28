/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTest

/-! # A common momentum representative for every observation time -/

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

variable {t u v s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

theorem product_int {F H : Space → ℝ} (m : Measurable F)
    (b : ∀ᵐ p ∂PhaseMoment.cap D, ‖F p‖ ≤ K) (c : Continuous H) :
    Integrable (fun p => F p * H p) (PhaseMoment.cap D) := by
  have j : Integrable H (PhaseMoment.cap D) :=
    (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  exact j.bdd_mul m.aestronglyMeasurable b

theorem by_species {w l : Species.Momentum → ℝ} {F : Space → ℝ}
    (h : Spatial.Matches D i w F) (m : Measurable F) (b : ∀ᵐ p ∂PhaseMoment.cap D, ‖F p‖ ≤ K)
    (c : Continuous (fun p => l (i,p))) (off : ∀ j, j ≠ i → ∀ p, l (j,p) = 0) :
    (∫ y, w y * l y ∂Species.μ) = ∫ p, F p * l (i,p) ∂PhaseMoment.cap D := by
  apply Spatial.select_integral _ (product_int m b c)
  · filter_upwards [h] with p hp
    rw [hp]
    by_cases e : p ∈ ball (0:Space) D <;> simp [e]
  exact fun j h p => by rw [off j h p,mul_zero]

variable (v : Spatial.Profiles d par f M N D)

theorem f_meas (i : Fin 6) (t : ℝ) (X : Space) : Measurable (v.f i t X) :=
  (v.meas_f i).comp (show Measurable (fun p : Space => ((t,X),p)) by fun_prop)

theorem q_meas (i : Fin 6) (t : ℝ) (X : Space) : Measurable (v.Q i t X) :=
  (v.meas_Q i).comp (show Measurable (fun p : Space => ((t,X),p)) by fun_prop)

theorem f_bound (i : Fin 6) (t : ℝ) (X : Space) :
    ∀ᵐ p ∂PhaseMoment.cap D, ‖v.f i t X p‖ ≤ M := by
  filter_upwards [v.bounds i t X] with p hp
  exact (Real.norm_of_nonneg hp.1.1).le.trans hp.1.2

theorem q_bound (i : Fin 6) (t : ℝ) (X : Space) :
    ∀ᵐ p ∂PhaseMoment.cap D, ‖v.Q i t X p‖ ≤ N :=
  (v.bounds _ _ _).mono fun _ h => h.2

theorem f_int (i : Fin 6) (t : ℝ) (X : Space) {H : Space → ℝ} (c : Continuous H) :
    Integrable (fun p => v.f i t X p * H p) (PhaseMoment.cap D) :=
  product_int (f_meas v i t X) (f_bound v i t X) c

theorem q_int (i : Fin 6) (t : ℝ) (X : Space) {H : Space → ℝ} (c : Continuous H) :
    Integrable (fun p => v.Q i t X p * H p) (PhaseMoment.cap D) :=
  product_int (q_meas v i t X) (q_bound v i t X) c

theorem phase_at (test : Test φ) (off : ∀ j, j ≠ i → φ j = (fun _ => 0))
    (t : ℝ) (X : Space) :
    integralTest (cellTest φ (WithLp.toLp 2 (t,X))) (f t X) =
      ∫ p, v.f i t X p * φ i (t,X,p) ∂PhaseMoment.cap D := by
  exact by_species (l:=fun y => φ y.1 (t,X,y.2)) (v.phase i t X)
    (f_meas v _ _ _) (f_bound v _ _ _)
    ((test.cont _).comp (by fun_prop : Continuous (fun p : Space => (t,X,p))))
    (fun j h p => by rw [off j h])

theorem source_at (test : Test φ) (off : ∀ j, j ≠ i → φ j = (fun _ => 0))
    (t : ℝ) (X : Space) :
    (∫ y, rawLaw d par (f t X) y * cellTest φ (WithLp.toLp 2 (t,X)) y ∂Species.μ) =
      ∫ p, v.Q i t X p * φ i (t,X,p) ∂PhaseMoment.cap D := by
  exact by_species (l:=fun y => φ y.1 (t,X,y.2)) (v.source i t X)
    (q_meas v _ _ _) (q_bound v _ _ _)
    ((test.cont _).comp (by fun_prop : Continuous (fun p : Space => (t,X,p))))
    (fun j h p => by rw [off j h])

end Conduction.Transit.Heat
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
