/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetProjectionTrack

/-! # Convolution against an arbitrary continuous drive -/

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
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

variable (a : Spectrum) {G : ℝ → PhaseHilbert}
theorem slope_cont (q L : ℝ) (cg : ContinuousOn G (Ici 0)) :
    ContinuousOn (a.applyTo q L G) (Ici 0) := by
  let f (s t : ℝ) := a.kernel q L (s-t) (G (max 0 t))
  have g : ContinuousOn (fun y : ℝ × ℝ => G (max 0 y.2)) univ :=
    cg.comp (continuous_const.max continuous_snd).continuousOn
      fun _ _ => le_max_left ..
  have c : Continuous (Function.uncurry f) := continuousOn_univ.mp <|
    a.kernel_cont _ _ (continuous_fst.sub continuous_snd).continuousOn g
  have j : Continuous (fun s => ∫ t in (0:ℝ)..s, f s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c continuous_id'
  apply j.continuousOn.congr
  intro s p
  dsimp only
  rw [intervalIntegral.integral_of_le p,Spectrum.applyTo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
  simp only [f,max_eq_right m.1.le]

theorem consistent_bound (m : ∀ t ∈ Icc (0:ℝ) (T+1),
    Angular.Bound (⇑(G t) - X t) η) (h : Exposure.Profile X)
    (u : s ∈ Icc (0:ℝ) T) : ‖G s - pack (X s)‖ ≤ η := by
  have j := m s ⟨u.1,u.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have a := j.congr (EventuallyEq.rfl.sub (pack_ae (h.test s).mem).symm)
  rw [Lp.norm_def,eLpNorm_congr_ae (Lp.coeFn_sub ..)]
  exact a.le

theorem approximation_gap (q L : ℝ) (cg : ContinuousOn G (Ici 0))
    (m : ∀ t ∈ Icc (0:ℝ) (T+1),
    Angular.Bound (⇑(G t) - X t) η) (h : Exposure.Profile X)
    (p : 0 < η) (u : s ∈ Icc (0:ℝ) T) :
    ‖a.applyTo q L G s - a.applyTo q L (fun t => pack (X t)) s‖ ≤
      T*‖Exposure.current q L‖ * η := by
  let C := ‖Exposure.current q L‖
  have i := a.integrable q (L:=L)
    (cg.mono (show Icc (0:ℝ) s ⊆ Ici 0 from fun _ k => k.1))
  have j := a.integrable q (L:=L) (s:=s) (P:=fun t => pack (X t)) h.strong.continuousOn
  rw [Spectrum.applyTo,Spectrum.applyTo,← integral_sub i j]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C:=C*η) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t w
    have r := consistent_bound m h (show t ∈ Icc (0:ℝ) T from ⟨w.1.le,w.2.trans u.2⟩)
    rw [← map_sub]
    exact (a.kernel_contract q L _ _).trans (mul_le_mul_of_nonneg_left r (norm_nonneg _))
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le u.1,sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right u.2 (norm_nonneg _)) p.le
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
