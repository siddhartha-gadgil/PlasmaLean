/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumDetectCompare
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumSpecies
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureOperators

/-! # Projection of the square-integrable field onto an arbitrary local current direction -/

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


namespace Helium
open LaunchStress
open Bath (Direction)
open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open Rel.Collision (Incident)
variable {i : Incident} {p q j : Space} {o : Direction} {a : ℝ}
variable {f : ℝ → ℝ}

def detector (f : ℝ → ℝ) (u : Species.Momentum) :=
  if u.1 = 4 then f (kinetic u.2) else 0

theorem detector_mask (m : Measurable f) {C : ℝ} (k : ∀ x, ‖f x‖ ≤ C) :
    Mask (detector f) C := by
  have h : 0 ≤ C := (norm_nonneg _).trans (k 0)
  refine ⟨Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (m.comp (kinetic_continuous.measurable.comp measurable_snd)) measurable_const,?_⟩
  intro y
  rw [← Real.norm_eq_abs]
  unfold detector
  split
  · exact k _
  rwa [norm_zero]

theorem detector_support (d : BalancedPulse b W S w Λ L F hi rate) (f : ℝ → ℝ) :
    ∀ᵐ z ∂Species.ν, z ∈ exteriorSlab L → detector f z.2 * source d 0 z = 0 := by
  have h : ∀ᵐ z ∂Species.ν, z.2.1 ≠ 4 ∨ ‖z.2.2‖ ≤ L ∨ source d 0 z = 0 := by
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · filter_upwards [shell d] with z a
      apply (Measure.ae_prod_iff_ae_ae _).mpr
      · filter_upwards with i
        by_cases b : i = 4
        · subst i
          filter_upwards [a] with p g
          exact Or.inr (or_iff_not_imp_right.mpr fun x => (g x).2)
        exact ae_of_all _ fun _ => Or.inl b
      · change MeasurableSet ({u : Species.Momentum | u.1 = 4}ᶜ ∪
          ({u | ‖u.2‖ ≤ L} ∪ {u | source d 0 (z,u) = 0}))
        apply MeasurableSet.union
        · exact (measurableSet_eq_fun measurable_fst measurable_const).compl
        apply MeasurableSet.union
        · exact measurableSet_le measurable_snd.norm measurable_const
        exact measurableSet_eq_fun ((Lp.stronglyMeasurable (source d 0)).measurable.comp
          (measurable_const.prodMk measurable_id)) measurable_const
    · change MeasurableSet ({z : Species.Phase | z.2.1 = 4}ᶜ ∪
        ({z | ‖z.2.2‖ ≤ L} ∪ {z | source d 0 z = 0}))
      apply MeasurableSet.union
      · exact (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).compl
      apply MeasurableSet.union
      · exact measurableSet_le (measurable_snd.comp measurable_snd).norm measurable_const
      exact measurableSet_eq_fun (Lp.stronglyMeasurable (source d 0)).measurable measurable_const
  filter_upwards [h] with z k g
  rcases k with a|a|a
  · simp [detector,a]
  · exact False.elim (g ⟨mem_univ _,mem_closedBall_zero_iff.mpr a⟩)
  rw [a,mul_zero]

theorem read_direction (d : BalancedPulse b W S w Λ L F hi rate) (m : Measurable f)
    {C : ℝ} (k : ∀ x, ‖f x‖ ≤ C) :
    ∀ᵐ z : Space, ∀ E : Space,
      Sensor.direction E (read (chargeUnit ε) L (detector f) (source d 0) z) =
        2*chargeUnit ε * reading (fun p => source d 0 (z,4,p)) E f := by
  have v := (detector_mask m k).mem (source d 0)
  filter_upwards [toCurrent_eq (chargeUnit ε) L v,
    uncut_part (chargeUnit ε) v (detector_support d f)] with z w u E
  rw [read,w,u.2,← (Sensor.direction E).integral_comp_comm u.1,
    integral_prod _ ((Sensor.direction E).integrable_comp u.1),integral_count,
    Finset.sum_eq_single (4:Fin 6)]
  · rw [reading,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    rw [map_smul,smul_eq_mul,Tritium.direction_weight]
    simp only [detector,ite_true]
    change f (kinetic p) * source d 0 (z,4,p) *
      (2*chargeUnit ε * ⟪Average.V Collision.A p,E⟫) = _
    ring
  · intro i _ ne
    apply integral_eq_zero_of_ae
    filter_upwards with p
    simp [detector,ne]
  simp

end Helium
end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
