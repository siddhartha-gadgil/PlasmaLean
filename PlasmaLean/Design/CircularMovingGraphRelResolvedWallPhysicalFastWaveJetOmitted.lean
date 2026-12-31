/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetProducts

/-! # At large fast-helium exposure the corresponding source current is omitted -/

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

def surviving (m : Species.Momentum) := if m.1 = 4 then (0:ℝ) else 1

theorem survivor_mask : Mask surviving 1 := by
  constructor
  · exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      measurable_const measurable_const
  intro m
  unfold surviving
  split <;> norm_num

theorem kernel_omit (r : Physical d L hi α K) (s : ℝ) :
    withoutFast.kernel (chargeUnit ε) L s (pack (driver r)) =
      Exposure.read (chargeUnit ε) L surviving (pack (driver r)) := by
  rw [Spectrum.kernel,ContinuousLinearMap.comp_apply,(withoutFast.mask s).read]
  refine read_ext r (withoutFast.mask s) survivor_mask ?_
  intro z _ _ p
  simp [Spectrum.multiplier,withoutFast,surviving,p]
end Spectral

open Onset.Exposure Spectral

theorem heliumLimit_eq (r : Physical d L hi α K) :
    heliumLimit r = -(1/2:ℝ) • Exposure.read (chargeUnit ε) L
      surviving (pack (driver r)) := by
  have z (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      withoutFast.applyTo (chargeUnit ε) L (fun _ => pack (driver r)) s =
        s • Exposure.read (chargeUnit ε) L surviving (pack (driver r)) := by
    rw [Spectrum.applyTo]
    simp only [kernel_omit r,setIntegral_const,Real.volume_real_Ioc_of_le hs.1.le,sub_zero]
  rw [heliumLimit,Spectral.term,setIntegral_congr_fun measurableSet_Ioc z,integral_smul_const,
    ← intervalIntegral.integral_of_le zero_le_one,integral_id,neg_smul]
  norm_num

theorem helium_saturated (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ M > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), three α*t ≤ c → M ≤ α 4*t →
      ‖(t^2)⁻¹ • regular r t - heliumLimit r₀‖ ≤ η := by
  obtain ⟨c,q,u⟩ := helium_response r₀ h (half_pos p)
  obtain ⟨M,m⟩ := eventually_atTop.1 ((helium_infinite r₀).eventually
    (Metric.ball_mem_nhds _ (half_pos p)))
  refine ⟨c,q,max 1 M,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro α f K r t pt l e
  have w := m _ ((le_max_right ..).trans e)
  rw [dist_eq_norm] at w
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (u α f r t pt l) w.le).trans_eq (add_halves _))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
