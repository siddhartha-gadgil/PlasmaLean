/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimSeparate

/-! # All polarization readings at every finite or infinite exposure -/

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

namespace Strip
open Velocity LaunchStress Mollifier.Residual
open Spectrum (speedSq speedSq_nonneg speed_integrable quarter_speed trace_nonneg speed_trace
  base label label_formula multiplier finite)
variable {e : Space}
variable (a : Spectrum) (r : Physical d L hi α K) (hL : b.Q ≤ L)
variable {V : MaxwellGroup.State}

include hL in
theorem slope_pos (Φ : MaxwellGroup.State →L[ℝ] ℝ)
    (h : ∀ s ≥ (0:ℝ), ∀ t : ℝ, 0 < Φ (instant a r s t + V))
    (p : 0 < s) : 0 < Φ (a.applyTo (chargeUnit ε) L (orbitDrive r a) s + s • V) := by
  have i := a.integrable (chargeUnit ε) (L:=L)
    ((Spectral.driver_cont r hL a).mono (show Icc (0:ℝ) s ⊆ Ici 0 from Icc_subset_Ici_self))
  have j := integrableOn_const (C:=V) (μ:=volume) (s:=Ioc (0:ℝ) s) measure_Ioc_lt_top.ne
  have k := Spectrum.integral_pos (fun t => instant a r t (s-t) + V) Φ p (i.add j)
    fun t m => h _ m.1.le _
  unfold instant at k
  rw [integral_add i j,setIntegral_const,Real.volume_real_Ioc_of_le p.le,sub_zero] at k
  exact k

include hL in
theorem average_pos (Φ : MaxwellGroup.State →L[ℝ] ℝ)
    (h : ∀ s ≥ (0:ℝ), ∀ t : ℝ, 0 < Φ (instant a r s t + V)) :
    0 < Φ ((-2:ℝ) • responseAt r a + V) := by
  have i : IntegrableOn (a.applyTo (chargeUnit ε) L (orbitDrive r a)) (Ioc (0:ℝ) 1) := ((Spectral.slope_cont a _ _ (Spectral.driver_cont r hL a)).mono (show Icc (0:ℝ) 1 ⊆ Ici 0 from Icc_subset_Ici_self)
    ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have j : IntegrableOn (fun t : ℝ => t • V) (Ioc (0:ℝ) 1) :=
    (continuous_id'.smul continuous_const).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have k := Spectrum.integral_pos (fun t => a.applyTo (chargeUnit ε) L (orbitDrive r a) t + t • V) Φ zero_lt_one (i.add j)
    fun t m => slope_pos a r hL Φ h m.1
  rw [integral_add i j,integral_smul_const,← intervalIntegral.integral_of_le (f:=fun x : ℝ => x) zero_le_one,
    integral_id] at k
  have u : (2:ℝ) • ((∫ t in Ioc (0:ℝ) 1, a.applyTo (chargeUnit ε) L (orbitDrive r a) t) + (((1:ℝ)^2-0^2)/2) • V) = (-2:ℝ) • responseAt r a + V := by
    simp only [smul_add,smul_smul,responseAt,term,smul_neg,neg_smul]
    norm_num
  rw [← u,map_smul,smul_eq_mul]
  exact mul_pos (by norm_num) k

variable {a}
include hL in
theorem detect (j : a.Fixed) {A B : ℝ} (u : 0 ≤ A) (v₁ : 0 ≤ B) (n : ‖e‖ = 1)
    (pδ : 0 < δ) (f : Space) (sk : f = e ∨ rateRead d (Sensor.rim v w Λ δ) e = 0) :
    Sensor.probe (Sensor.rim v w Λ δ) e ((-2:ℝ) • responseAt r a) +
      Sensor.probe (Sensor.rim v w Λ δ) f (offset d A B) ≠ 0 := by
  obtain ⟨Φ,q,k⟩ := separate r hL u v₁ n pδ f sk
  rw [← lift_probe e f _ n,← map_add]
  exact fun h => (average_pos a r hL Φ (k a j)).ne (q _ h).symm

end Strip
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
