/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetPredictionLimit

/-! # The limiting measured electric energies in both fast channels -/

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


open Onset.Exposure

theorem extended_electric (r : Physical d L hi α K) (h : b.Q ≤ L)
    (s u : ℝ) (j k : ℝ≥0∞) :
    Onset.project (extendedJet r s u j k) = extendedJet r s u j k := by
  let a := exposurePair j k
  let X := Spectral.orbitDrive r a
  have c : ContinuousOn X (Ici 0) := Spectral.driver_cont r h a
  have l : IntegrableOn (a.applyTo (chargeUnit ε) L X) (Ioc 0 1) :=
    ((Spectral.slope_cont _ _ _ c).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [extendedJet,tangent_jet r,map_add,map_sub,jet_electric,jet_electric,
    extended,Spectral.responseAt,Spectral.term,map_neg,← Onset.project.integral_comp_comm l]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc (fun t _ => ?_)
  rw [Spectrum.applyTo,← Onset.project.integral_comp_comm
    (a.integrable (chargeUnit ε) (L:=L) (c.mono Icc_subset_Ici_self))]
  refine setIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
  rw [Spectrum.kernel,ContinuousLinearMap.comp_apply,(a.mask (t-s)).read,Exposure.read]
  exact project_current _ _ ((a.mask (t-s)).mem _)

theorem pair_measured {ι : Type*} {f : Filter ι} [f.IsCountablyGenerated] {A : ι → Fin 6 → ℝ} {R T : ι → ℝ}
    {p q : ℝ} {u₁ u₄ : ℝ≥0∞} (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (pos : ∀ᶠ i in f, 0 < T i)
    (kT : Tendsto T f (𝓝 0))
    (ht : Tendsto (fun i => ENNReal.ofReal (A i 1*T i)) f (𝓝 u₁))
    (ha : Tendsto (fun i => ENNReal.ofReal (A i 4*T i)) f (𝓝 u₄))
    (u : Tendsto (fun i => A i 0) f (𝓝 p))
    (v₁ : Tendsto (fun i => A i 2) f (𝓝 q)) (g : MeasurableSet D) :
    let V := (-2:ℝ) • extendedJet r₀ p q u₁ u₄
    Tendsto (fun i => polarized (r i) D e (T i) / T i^4) f (𝓝 (Sensor.price D e V)) ∧
      Tendsto (fun i => totalJoules (r i) (T i) / T i^4) f (𝓝 (totalPrice V)) := by
  intro V
  have z := Onset.project.continuous.continuousAt.tendsto.comp
    ((pair_joint r₀ m r h pos kT ht ha u v₁).const_smul (-2:ℝ))
  rw [map_smul,extended_electric r₀ m] at z
  have j : Tendsto (fun i => signature (r i) (T i)) f (𝓝 V) := z
  have a : ∀ᶠ i in f, T i ∈ Icc (0:ℝ) 10 := by
    filter_upwards [pos,kT.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 10))]
      with i p q
    exact ⟨p.le,q.le⟩
  have k := (Sensor.probe D e).continuous.continuousAt.tendsto.comp j
  constructor
  · exact (((k.norm.pow 2).const_mul (pressureUnit*SI.light^3)).div_const 8).congr'
      (a.mono fun i l => (normalized_energy D e (r i) g l).1.symm)
  exact (((j.norm.pow 2).const_mul (pressureUnit*SI.light^3)).div_const 8).congr'
    (a.mono fun i l => (normalized_energy D e (r i) g l).2.symm)

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
