/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullEstimate

/-! # All-rate electric and magnetic expansion with exact Maxwell propagation -/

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

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Onset.Exposure Spectral

theorem orbit_bounded (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) :
    ∃ B > (0:ℝ), ∀ A : Spectrum, ‖orbitJet r₀ A‖ ≤ B := by
  obtain ⟨R,q,h⟩ := Full.force_bound r₀ p
  let C := ‖Exposure.current (chargeUnit ε) L‖ * R
  have w : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1,by positivity,fun A => ?_⟩
  rw [orbitJet,Spectral.term,norm_neg]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C:=C) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t m
    unfold Spectrum.applyTo
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (C:=C) measure_Ioc_lt_top.ne) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r j
      exact (Spectrum.kernel_contract _ _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _))
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le m.1.le,sub_zero]
    exact mul_le_of_le_one_left w m.2
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le zero_le_one,sub_zero,one_mul]
  exact le_add_of_nonneg_right zero_le_one

theorem fullJet_zero (r₀ : Physical d L hi a K₀) (α : Fin 6 → ℝ) :
    fullJet r₀ α 0 = jet r₀ 0 0 := by
  have h : Spectrum.atTime α 0 = Spectrum.base := by
    simp [Spectrum.atTime,Spectrum.base]
    rfl
  have k : Full.driver r₀ Spectrum.base = fun _ => pack (Release.driver r₀) := by
    funext s
    have v : Full.stage Spectrum.base s = Full.realTime 0 0 := by
      funext i
      simp [Full.stage,Spectrum.base,Spectrum.finite,Full.realTime]
    have a : Spectral.moving d 0 0 = Spectral.orbit d 0 := by
      rw [Spectral.orbit_zero,Spectral.moving,Angular.angular_zero]
    have j : data (Spectral.orbit d 0) = d.profile.data.total := by
      apply Lp.ext
      exact (datum_ae (Spectral.orbit_mem d 1 le_rfl)).trans
        (by rw [Spectral.orbit_zero]; exact EventuallyEq.symm d.profile.data.law)
    rw [Full.driver,v,Full.force,Full.state_real (α:=0) d (fun _ => le_rfl) le_rfl,a,
      Spectral.drive,Spectral.scattering,j,Spectral.orbit_zero]
    rfl
  rw [fullJet,h,orbitJet,k]
  exact term_idle r₀ (by simp [Spectrum.base,Spectrum.finite])

/-- Explicit two-term Maxwell increment. The first term uses only the
two release dipoles, propagated without freezing the Maxwell group. -/
def fullIncrement (r₀ : Physical d L hi a K₀) (α : Fin 6 → ℝ) (t : ℝ) :=
  Full.dipoles d α t + (t^2) • fullJet r₀ α t

theorem full_law (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t ∈ Ioc (0:ℝ) c,
        ‖actual r t - field v d.width d.length - fullIncrement r₀ α t‖ ≤ η*t^2 := by
  obtain ⟨c,i,w⟩ := full_estimate r₀ m p
  refine ⟨c,i,?_⟩
  intro α h K r t j
  have z := mul_le_mul_of_nonneg_left (w α h r t j) (norm_nonneg (t^2))
  rw [← norm_smul,smul_sub,smul_inv_smul₀ (pow_ne_zero 2 j.1.ne'),
    Real.norm_of_nonneg (sq_nonneg t),mul_comm (t^2) η,Full.remainder,sub_sub] at z
  exact z

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
