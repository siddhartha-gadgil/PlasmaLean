/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedVirialRigid
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetInductionSign

/-! # Strictly positive virial correction for a prepared pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground InnerProductSpace
open scoped Classical
open Mollifier Mollifier.Residual LaunchStress

namespace Virial

variable {τ β : ℝ} {v : Device τ β} {r M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}

open Kernel Resolved Resolved.WallPhysical
open Resolved.WallPhysical.Fast.Wave.Release
open Mild.Pulse.Spatial

variable {c ε w Λ : ℝ} {x : Zone v.a c 1}
    {b : Family J x (chargeUnit ε) M 10} {W : Set Space} {D : ℝ → Ray.MatrixField}
    (d : Loaded b W D w Λ)

include d

/-- Equality would make the smoothed field locally constant and hence
its curl zero, contradicting the nonzero launch current. -/
theorem strict_mixing :
    (∫ y, ‖smoothField (w/Λ) (selfField v) y‖^2) < ∫ y, ‖selfField v y‖^2 := by
  have p := div_pos d.width d.length
  refine lt_of_le_of_ne (mixing v p).2 ?_
  intro h
  apply entry_ne d
  apply Lp.ext
  filter_upwards [entry_ae d,Lp.coeFn_zero (α:=Space) (μ:=volume)
    (p:=2) (E:=MaxwellGroup.Fiber)] with z j e
  rw [j,e]
  have t : Continuous (Dilation.back Λ) := by unfold Dilation.back; fun_prop
  have f := (rigid v p h (Dilation.back Λ z)).comp_tendsto (t.tendsto z)
  have k : fieldCurl (Traces.physical v w Λ) z = 0 := by
    rw [fieldCurl,Traces.physical,f.fderiv_eq]
    simp [Function.comp_def,curlOp]
  rw [k,map_zero]
  rfl

/-- For each positive smoothing width and each valid SI launch, the
integrated scalar kinetic pressure is strictly above the stepped value. -/
theorem strict_lower :
    32 * Stability.pulseVolume v.v < ∫ y, pressure J (w/Λ) (D (w/Λ)) y := by
  rw [gain d]
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr (strict_mixing d)) (by norm_num))

end Virial
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
