/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullSaturated

/-! # A compact family of dipole moment multipliers -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open Onset.Exposure
open Onset.Relaxation
namespace Moment
open Spectral.Full (decay decay_cont)

variable {a₀ : Preparation} {Z₀ : Zone a₀ c 1} {q R G₀ : ℝ}
    {Ω : Set Space} {Y₀ : Data} (l : SpatialLaunch Z₀ q R G₀ K Ω Y₀)
    {X : Species.Phase → ℝ}

/-- Lost dipole weight multiplied by velocity. The angular rate at the
origin does not affect the symbol because velocity vanishes there. -/
def speed (q : ℝ) (i : Fin 6) (u : ℝ≥0∞) (y : Species.Momentum) :=
  (unitRate i y.1 * (1 - decay 1 (ENNReal.ofReal (2/‖y.2‖^3)*u))) • base q y

theorem speed_real (q : ℝ) (i : Fin 6) (p : 0 ≤ t) :
    speed q i (ENNReal.ofReal t) = masked q i t := by
  funext y
  rw [speed,masked,Relaxation.lost,Spectral.Full.decay,ite_eq_right
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal p,ENNReal.toReal_ofReal (show 0 ≤ 2/‖y.2‖^3 by positivity)]
  ring_nf

theorem speed_le (q : ℝ) (i : Fin 6) (u : ℝ≥0∞) (y : Species.Momentum) :
    ‖speed q i u y‖ ≤ ‖base q y‖ := by
  have a (A : ℝ≥0∞) : |1-decay 1 A| ≤ 1 := by
    unfold Spectral.Full.decay
    split
    · simp
    apply abs_le.mpr
    have w := Real.exp_le_one_iff.mpr (show -1*A.toReal ≤ 0 by
      simp [ENNReal.toReal_nonneg])
    constructor <;> linarith [Real.exp_pos (-1*A.toReal)]
  have m : |unitRate i y.1| ≤ 1 := by unfold unitRate; split <;> simp
  rw [speed,norm_smul,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) m).trans (a _))

theorem speed_cont (q : ℝ) (i : Fin 6) : Continuous (Function.uncurry (speed q i)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u,j,p⟩
  have b : Continuous (fun v : ℝ≥0∞ × Species.Momentum => base q v.2) :=
    (base_cont q).comp continuous_snd
  by_cases h : p = 0
  · subst p
    change Tendsto _ _ (𝓝 (speed q i u (j,0)))
    rw [speed,base_zero,smul_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have z := b.norm.tendsto (u,j,0)
    simp only [base_zero,norm_zero] at z
    exact squeeze_zero (fun _ => norm_nonneg _) (fun v => speed_le q i v.1 v.2) z
  have c : ContinuousAt (fun v : ℝ≥0∞ × Species.Momentum =>
      ENNReal.ofReal (2/‖v.2.2‖^3)) (u,j,p) := by
    have m : ‖((u,j,p) : ℝ≥0∞ × Species.Momentum).2.2‖^3 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.mpr h)
    have n : ContinuousAt (fun v : ℝ≥0∞ × Species.Momentum =>
        2/‖v.2.2‖^3) (u,j,p) := by fun_prop
    exact ENNReal.continuous_ofReal.continuousAt.comp n
  have a : Continuous (unitRate i) := continuous_of_discreteTopology
  have k : 0 < 2/‖p‖^3 := by have := norm_pos_iff.mpr h; positivity
  have z := ENNReal.Tendsto.mul c.tendsto (Or.inl (ENNReal.ofReal_pos.mpr k).ne')
    continuous_fst.continuousAt.tendsto (Or.inr ENNReal.ofReal_ne_top)
  exact (((a.comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.mul
    (tendsto_const_nhds.sub ((decay_cont zero_lt_one).continuousAt.tendsto.comp z))).smul
      b.continuousAt.tendsto)

end Moment

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
