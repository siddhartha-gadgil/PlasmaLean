/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSemigroup

/-! # The inverse dipole weight integrated through infinite exposure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure


theorem inverse_mask (L : ℝ) : Mask (inverseMask L) (|L|^3/2) := by
  constructor
  · unfold inverseMask
    apply Measurable.ite
    · exact ((measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_le measurable_snd.norm measurable_const))
    all_goals fun_prop
  intro y
  unfold inverseMask
  split
  next h =>
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exact h.2.trans (le_abs_self _)
  rw [abs_zero]
  positivity

theorem rate_integral (L : ℝ) (y : Species.Momentum) :
    (∫ s in Ioi 0, rateMask L s y) = inverseMask L y := by
  by_cases h : y.1 = 1 ∧ ‖y.2‖ ≤ L
  · rw [inverseMask,ite_eq_left h]
    rcases (norm_nonneg y.2).eq_or_lt with u|u
    · simp [rateMask,← u]
    have p : -(2/‖y.2‖^3) < 0 := by exact neg_neg_of_pos (by positivity)
    simp only [rateMask,ite_eq_left (show y.1 = 1 ∧ 0 < ‖y.2‖ ∧ ‖y.2‖ ≤ L from
      ⟨h.1,u,h.2⟩),integral_exp_mul_Ioi p,mul_zero,Real.exp_zero]
    field_simp
  have n : ¬ (y.1 = 1 ∧ 0 < ‖y.2‖ ∧ ‖y.2‖ ≤ L) := fun k => h ⟨k.1,k.2.2⟩
  simp only [rateMask,inverseMask,ite_eq_right h,ite_eq_right n,integral_zero]

theorem decay_integral (L : ℝ) (X : PhaseHilbert) :
    IntegrableOn (fun s => attenuation L s X) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (gap_pos L)) 0).mul_const ‖X‖).mono'
    (((attenuation_cont L X).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s u
  exact attenuation_bound L X (le_of_lt u)

theorem product_integral (L : ℝ) (X Y : PhaseHilbert) :
    Integrable (Function.uncurry (fun s (z : Species.Phase) =>
      rateMask L s z.2 * (X z * Y z))) ((volume.restrict (Ioi 0)).prod Species.ν) := by
  have b := (integrableOn_exp_mul_Ioi (neg_neg_of_pos (gap_pos L)) 0).mul_prod
    ((Lp.memLp X).integrable_mul (Lp.memLp Y)).norm
  apply b.mono'
  · have m : Measurable (fun p : ℝ × Species.Phase => rateMask L p.1 p.2.2) := by
      unfold rateMask
      apply Measurable.ite
      · exact ((measurableSet_eq_fun measurable_snd.snd.fst measurable_const).inter
          ((measurableSet_lt measurable_const measurable_snd.snd.snd.norm).inter
            (measurableSet_le measurable_snd.snd.snd.norm measurable_const)))
      all_goals fun_prop
    exact (m.mul ((Lp.stronglyMeasurable X).measurable.comp measurable_snd |>.mul
      ((Lp.stronglyMeasurable Y).measurable.comp measurable_snd))).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioi)] with z h
  change ‖rateMask L z.1 z.2.2 * (X z.2 * Y z.2)‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((rate_mask L (le_of_lt h)).bd _) (norm_nonneg _)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
