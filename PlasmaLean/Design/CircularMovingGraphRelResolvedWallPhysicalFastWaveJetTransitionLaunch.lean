/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetTransition

/-! # The two-exposure coefficient is determined by the common launch -/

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

open Onset.Exposure Spectral

theorem transition_zero (r : Physical d L hi α K) (s : ℝ) :
    transition r 0 s = fastHelium r s := by
  have u : pairSpectrum 0 s = heliumSpectrum s := by
    unfold pairSpectrum heliumSpectrum
    congr 1
    funext i
    by_cases k : i = 1 <;> simp [k]
  have v : data (Spectral.orbit d 0) = d.profile.data.total := by
    apply Lp.ext
    exact (datum_ae (Spectral.orbit_mem d 1 le_rfl)).trans
      (by rw [Spectral.orbit_zero]; exact EventuallyEq.symm d.profile.data.law)
  have z : orbitDrive r (heliumSpectrum s) = fun _ => pack (driver r) := by
    funext t
    have k : (1:Fin 6) ∉ (heliumSpectrum s).lost := by simp [heliumSpectrum,Spectrum.finite]
    have j : (heliumSpectrum s).k 1 = 0 := by simp [heliumSpectrum,Spectrum.finite]
    rw [orbitDrive,ite_eq_right k,j,zero_mul,Spectral.source,Spectral.drive,
      Spectral.scattering,v,Spectral.orbit_zero]
    rfl
  rw [transition,u,responseAt,z,fastHelium]

theorem transition_fixed (r₀ : Physical d L hi a K₀) (r : Physical d L hi α K)
    (u o : ℝ) :
    transition r u o = transition r₀ u o := by
    exact rfl

theorem transition_bounded (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) :
    ∃ B > (0:ℝ), ∀ u s : ℝ, ‖transition r₀ u s‖ ≤ B := by
  obtain ⟨R,q,h⟩ := driver_bounded r₀ p
  let C := ‖Exposure.current (chargeUnit ε) L‖ * R
  have w : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by positivity,fun u s => ?_⟩
  rw [transition,responseAt,Spectral.term,norm_neg]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C:=C) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
    unfold Spectrum.applyTo
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C:=C) measure_Ioc_lt_top.ne) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r j
      exact (Spectrum.kernel_contract _ _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (h _ r j.1.le) (norm_nonneg _))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le m.1.le,sub_zero]
    exact mul_le_of_le_one_left w m.2
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_mul]
  exact le_add_of_nonneg_right zero_le_one

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
