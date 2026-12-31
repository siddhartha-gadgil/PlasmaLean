/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFuelDrive

/-! # Exponential approach of the tritium drive to angular equilibrium -/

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

section
variable (d : Loaded b W S w Λ) (hL : b.Q ≤ L)

def streamOrbit (s : ℝ) := pack (transport d (orbit d s))
def streamEnd := pack (transport d (resting d))

include hL in
theorem stream_eq (u : 0 ≤ s) :
    streamOrbit d s - streamEnd d =
      attenuation L (3*s) (streamOrbit d 0 - streamEnd d) :=
  interpolate (transport_mem d (resting_input d hL)) (transport_mem d (orbit_input d hL le_rfl))
    (transport_mem d (orbit_input d hL u)) u (transport_eq d u)
    (fun z h => (tritium_only d hL z h).2)

include hL in
theorem phase_eq (u : 0 ≤ s) :
    pack (orbit d s) - pack (resting d) =
      attenuation L (3*s) (pack (orbit d 0) - pack (resting d)) :=
  interpolate (resting_mem d 2) (orbit_mem d 2 le_rfl) (orbit_mem d 2 u) u
    (orbit_eq d s) (fun z h => (tritium_only d hL z h).1)

end

variable (r : Physical d L hi α K) (hL : b.Q ≤ L)

include hL in
theorem packed_cost :
    ∃ k ≥ (0:ℝ), ∀ {f g : Species.Phase → ℝ}, Input L f → Input L g →
      ‖pack (scattering r f) - pack (scattering r g)‖ ≤ k * ‖pack f - pack g‖ := by
  obtain ⟨k,p,u⟩ := cost_scattering r
  refine ⟨k,p,?_⟩
  intro f g h i
  rw [pack_sub (scattering_mem r hL h) (scattering_mem r hL i),size_pack (u h i).mem,
    pack_sub h.test.mem i.test.mem,size_pack (h.test.mem.sub i.test.mem)]
  exact (u h i).le

include hL in
theorem scattering_cont :
    ContinuousOn (fun t => pack (scattering r (orbit d t))) (Ici 0) := by
  obtain ⟨k,_,u⟩ := packed_cost r hL
  have v : ContinuousOn (fun t => pack (orbit d t)) (Ici 0) :=
    continuous_orbit fun _ e => phase_eq d hL e
  intro t ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have q := (tendsto_iff_norm_sub_tendsto_zero.mp (v t ht)).const_mul k
  rw [mul_zero] at q
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ q
  filter_upwards [self_mem_nhdsWithin] with s m
  exact u (orbit_input d hL m) (orbit_input d hL ht)

include hL in
theorem source_eq (u : 0 ≤ s) :
    source r s = pack (scattering r (orbit d s)) - streamOrbit d s :=
  (pack_sub (scattering_mem r hL (orbit_input d hL u)) (transport_mem d (orbit_input d hL u))).symm

include hL in
theorem finalSource_eq :
    finalSource r = pack (scattering r (resting d)) - streamEnd d :=
  (pack_sub (scattering_mem r hL (resting_input d hL)) (transport_mem d (resting_input d hL))).symm

include hL in
theorem source_cont : ContinuousOn (source r) (Ici 0) := by
  have h : ContinuousOn (streamOrbit d) (Ici 0) :=
    continuous_orbit fun _ e => stream_eq d hL e
  exact ((scattering_cont r hL).sub h).congr fun _ e => source_eq r hL e

include hL in
theorem source_decay :
    ∃ K ≥ (0:ℝ), ∀ s ≥ (0:ℝ),
      ‖source r s - finalSource r‖ ≤ K * Real.exp (-Exposure.gap L*s) := by
  obtain ⟨k,p,u⟩ := packed_cost r hL
  refine ⟨k * ‖pack (orbit d 0)-pack (resting d)‖ +
    ‖streamOrbit d 0 - streamEnd d‖,by positivity,?_⟩
  intro s hs
  have h : Real.exp (-Exposure.gap L*(3*s)) ≤ Real.exp (-Exposure.gap L*s) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith)
      (neg_nonpos.mpr (Exposure.gap_pos L).le))
  have g (X : PhaseHilbert) : ‖attenuation L (3*s) X‖ ≤ Real.exp (-Exposure.gap L*s) * ‖X‖ :=
    (attenuation_bound L X (by positivity)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [source_eq r hL hs,finalSource_eq r hL,sub_sub_sub_comm]
  refine (norm_sub_le ..).trans ?_
  have l := u (orbit_input d hL hs) (resting_input d hL)
  rw [phase_eq d hL hs] at l
  rw [stream_eq d hL hs,add_mul,mul_right_comm k,mul_comm ‖streamOrbit d 0 - streamEnd d‖,
    mul_assoc]
  exact add_le_add (l.trans (mul_le_mul_of_nonneg_left (g _) p)) (g _)
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
