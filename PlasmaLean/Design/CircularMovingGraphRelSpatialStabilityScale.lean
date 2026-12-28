/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityDevice
public import PlasmaLean.Design.CircularMovingGraphRelOperationRegions

/-! # Scaling the initial perturbation in a causal comparison ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

namespace Stability

/-- Squared norm of a homogeneous momentum profile. -/
def power (v : Cell) := ∫ y, v y ^ 2 ∂Species.μ

/-- No variation of the field is needed initially. The kinetic error
integrates with the volume of the observation ball. -/
theorem launch_bound {w w' : Total} {Y : Pulse.Exterior.Profile} {V : Cell}
    (b : Space) (J δ : ℝ) (near : Perturb.Near univ δ w w')
    (hit : ∀ᵐ z ∂ν, z.1 ∈ ball b J → w z = value Y 0 z.2)
    (v : MemLp (⇑V) 2 Species.μ) (l : ⇑V =ᵐ[Species.μ] value Y 0) :
    phaseDistance 0 b J w' Y 0 ≤ δ^2 * (volume.real (ball b J) * power V) := by
  rw [phaseDistance_eq,zero_add]
  let D := volume.restrict (ball b J)
  have : IsFiniteMeasure D := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have sq := (memLp_two_iff_integrable_sq v.aestronglyMeasurable).mp v
  have i : Integrable (fun z : Phase => V z.2 ^ 2) (D.prod Species.μ) := by
    simpa only [one_mul] using! (integrable_const (μ:=D) (1:ℝ)).mul_prod sq
  have f : (∫ z : Phase, V z.2^2 ∂D.prod Species.μ) = volume.real (ball b J) * power V := by
    rw [integral_prod _ i]
    change (∫ _ in ball b J, power V) = _
    rw [setIntegral_const,smul_eq_mul]
  have h : D.prod Species.μ = ν.restrict (ball b J ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ _
  rw [← f,← h,← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (i.const_mul _)
  have atZ : ∀ᵐ z ∂D.prod Species.μ, |w' z-w z| ≤ δ*|w z| ∧ w z = value Y 0 z.2 := by
    rw [h]
    filter_upwards [ae_restrict_of_ae near,ae_restrict_of_ae hit,
      ae_restrict_mem (measurableSet_ball.prod MeasurableSet.univ)] with z a m g
    exact ⟨a.1,m g.1⟩
  filter_upwards [atZ,Measure.quasiMeasurePreserving_snd.ae l] with z hz lz
  have e := pow_le_pow_left₀ (abs_nonneg _) hz.1 2
  rw [mul_pow,sq_abs (w z)] at e
  rw [Real.norm_eq_abs,lz,← hz.2]
  exact e

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
