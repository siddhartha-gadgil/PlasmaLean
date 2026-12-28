/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialProfiles

/-! # Bounds on the physical field and the singular angular response -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
/-- Representatives of the normalized total electromagnetic fields.
The agreement is local in the measurement domain. -/
structure Observed (W : Set Space) (U : MaxwellGroup.State) (H : Space → Space)
    (J : ℝ → MaxwellGroup.State) (K : ℝ) where
  E : ℝ → Space → Space
  B : ℝ → Space → Space
  measE : Measurable (Function.uncurry E)
  measB : Measurable (Function.uncurry B)
  nonneg : 0 ≤ K
  bound : ∀ t x, ‖E t x‖ ≤ K ∧ ‖B t x‖ ≤ K
  eq : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ x, x ∈ meterSet W →
    let Y := forced U (fun s => -J s) t x
    E t x = readE Y ∧ B t x = readB Y + H x

theorem angular_bound {R : ℝ} {rate : Fin 6 → ℝ → ℝ}
    (sg : Singular R rate) (i : Fin 6) (h : Space → ℝ) (ch : ContDiff ℝ ∞ h) :
    Measurable (fun p : Space => rate i ‖p‖ * AngleTest.lap h p) ∧
      ∃ C : ℝ, ∀ᵐ p ∂PhaseMoment.cap R, ‖rate i ‖p‖ * AngleTest.lap h p‖ ≤
        C * (1 + angularWeight p) := by
  obtain ⟨M,k⟩ := sg i
  have j : ContDiff ℝ 2 h := ch.of_le (by simp)
  obtain ⟨C,c⟩ := AngleTest.domination j k
  refine ⟨k.1.mul (AngleTest.lap_cont j).measurable,|C|,?_⟩
  filter_upwards [AngleTest.off_zero R] with p hp
  refine (Real.norm_eq_abs _).le.trans ((c p (ball_subset_ball (lt_add_one R).le hp.1)
    hp.2).1.trans ?_)
  rw [angularWeight,Real.rpow_neg (norm_nonneg _),Real.rpow_two,div_eq_mul_inv]
  exact mul_le_mul (le_abs_self _) (le_add_of_nonneg_left one_pos.le) (by positivity) (abs_nonneg _)

variable {W : Set Space} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {K : ℝ}

namespace Observed
variable (d : Observed W U H J K)

def force (e : ℝ) (i : Fin 6) (t : ℝ) (x p : Space) :=
  charges e i • (d.E t x + cross (V (masses i) p) (d.B t x))

theorem force_meas (e : ℝ) (i : Fin 6) :
    Measurable (fun z : (ℝ × Space) × Space => d.force e i z.1.1 z.1.2 z.2) :=
  ((d.measE.comp measurable_fst).add (continuous_cross.measurable.comp
    (((Average.V_smooth (masses_pos i)).continuous.measurable.comp measurable_snd).prodMk
      (d.measB.comp measurable_fst)))).const_smul (charges e i)

theorem force_bound (e : ℝ) (i : Fin 6) (t : ℝ) (x p : Space) :
    ‖d.force e i t x p‖ ≤ ‖charges e i‖ * (K+K) := by
  rw [force,norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (d.bound t x).1 ((norm_cross_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (Average.V_bound (masses_pos i) p)).trans
        (d.bound t x).2)))) (norm_nonneg _)

end Observed

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
