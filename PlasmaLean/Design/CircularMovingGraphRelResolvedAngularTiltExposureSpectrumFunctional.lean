/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumPositive

/-! # A common continuous cap functional on the Maxwell space -/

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
namespace Spectrum

open Plane
variable {κ : Space → ℝ} {A P Q j : Space → Space} {h g : ℝ → ℝ}
    {D a C η : ℝ} {e : Space}

def sample (κ : Space → ℝ) (η : ℝ) (h : ℝ → ℝ) (q : ℝ) (e : Space)
    (Y : MaxwellGroup.State) :=
  (κ ⁻¹' Ioc 0 η).indicator (fun z => (h (κ z)/q) * Sensor.direction e (Y z))

theorem functional (k : Continuous κ) (n : ∀ z, 0 ≤ κ z) (m : HasCompactSupport κ)
    (v : Weights h g η) (q : ℝ) (e : Space) (D : ℝ) :
    ∃ Φ : MaxwellGroup.State →L[ℝ] ℝ, ∀ Y : MaxwellGroup.State,
      Integrable (fun z => Plane.bump (level e D z) * sample κ η h q e Y z) ∧
      Φ Y = ∫ z, Plane.bump (level e D z) * sample κ η h q e Y z := by
  let U := κ ⁻¹' Ioc 0 η
  have b : MeasurableSet U := k.measurable measurableSet_Ioc
  have j : U ⊆ tsupport κ := fun z w => subset_tsupport κ (ne_of_gt w.1)
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by simpa using measure_lt_top_mono (μ:=volume) j m.isCompact.measure_lt_top⟩
  let f := fun z => Plane.bump (level e D z) * (h (min (κ z) η)/q)
  have c : Continuous f := by
    refine (bump_smooth.continuous.comp (level_smooth e D).continuous).mul
      ((v.hcont.comp_continuous (k.min continuous_const)
        (fun z => ⟨le_min (n z) v.pos.le,min_le_right ..⟩)).div_const q)
  obtain ⟨C,w⟩ := m.isCompact.exists_bound_of_continuousOn c.continuousOn
  have p : MemLp f 2 (volume.restrict U) := by
    apply MemLp.of_bound c.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem b] with z h
    exact w z (j h)
  let u := p.toLp f
  let Φ := (InnerProductSpace.toDual ℝ _ u).comp (Sensor.probe U e)
  refine ⟨Φ,fun Y => ?_⟩
  let l := fun z => Plane.bump (level e D z) * (h (κ z)/q * Sensor.direction e (Y z))
  have s : (fun z => Plane.bump (level e D z) * sample κ η h q e Y z) = U.indicator l := by
    funext z
    change Plane.bump (level e D z) * U.indicator
      (fun z => (h (κ z)/q) * Sensor.direction e (Y z)) z = U.indicator l z
    by_cases a : z ∈ U
    · rw [indicator_of_mem a,indicator_of_mem a]
    rw [indicator_of_notMem a,indicator_of_notMem a,mul_zero]
  have y : (fun z => ⟪u z,Sensor.probe U e Y z⟫) =ᵐ[volume.restrict U] l := by
    filter_upwards [ae_restrict_mem b,p.coeFn_toLp,Sensor.probe_ae U e Y] with z t i o
    unfold u
    rw [i,o,Real.inner_apply]
    simp only [f,min_eq_left t.2,l,Sensor.direction,ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply]
    ring
  rw [s,integral_indicator b]
  refine ⟨(integrable_indicator_iff b).mpr ((L2.integrable_inner u
      (Sensor.probe U e Y)).congr y),?_⟩
  exact (L2.inner_def u (Sensor.probe U e Y)).trans (integral_congr_ae y)

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
