/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullPair

/-! # Complete saturation of the four effective exposures -/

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

theorem cubeJet_saturated (r : Physical d L hi α K) (m : b.Q ≤ L)
    {A : Fin 6 → ℝ≥0∞} (e : ∀ j : Fin 6, j ≠ 3 → j ≠ 5 → A j = ⊤) :
    cubeJet r A = 0 := by
  let a : Spectrum := Full.decode (fun _ => ⊤)
  have f : ∀ t, a.multiplier t = 0 := by
    intro t
    funext z
    simp [a,Spectrum.multiplier,Full.decode]
  have k (t : ℝ) (X : PhaseHilbert) : a.kernel (chargeUnit ε) L t X = 0 := by
    rw [Spectrum.kernel,ContinuousLinearMap.comp_apply,(a.mask t).read]
    simp [Exposure.read,f]
    apply Lp.ext
    filter_upwards [toCurrent_eq (chargeUnit ε) L
      (show MemLp (fun _ => (0:ℝ)) 2 Species.ν from MemLp.zero),Lp.coeFn_zero 2 volume
        (E:=MaxwellGroup.Fiber)] with x u v
    rw [u,v]
    simp [currentPart]
  rw [cubeJet_four (B:=fun _ => ⊤) r m e,cubeJet,orbitJet,Spectral.term]
  change -(∫ s in Ioc (0:ℝ) 1, a.applyTo (chargeUnit ε) L (Full.driver r a) s) = 0
  simp [Spectrum.applyTo,k]

/-- If the four effective rates diverge faster than the inverse time,
the propagated release dipoles alone resolve the fields to second order. -/
theorem full_saturated {ι : Type*} {f : Filter ι} {A : ι → Fin 6 → ℝ} {R T : ι → ℝ}
    (r₀ : Physical d L hi a K₀) (m : b.Q ≤ L)
    (r : ∀ i, Physical d L hi (A i) (R i)) (h : ∀ i j, 0 ≤ A i j)
    (small : Tendsto T f (𝓝[>] 0))
    (j : ∀ k : Fin 6, k ≠ 3 → k ≠ 5 → Tendsto (fun i => A i k*T i) f atTop) :
    Tendsto (fun i => (T i^2)⁻¹ • Full.remainder (r i) (T i)) f (𝓝 0) := by
  let U : Fin 6 → ℝ≥0∞ := fun _ => ⊤
  let z (i : ι) (k : Fin 6) := if k = 3 ∨ k = 5 then ⊤ else Full.realTime (A i) (T i) k
  have l : Tendsto z f (𝓝 U) := by
    rw [tendsto_pi_nhds]
    intro k
    by_cases e : k = 3 ∨ k = 5
    · simp only [z,U,ite_eq_left e]
      exact tendsto_const_nhds
    simp only [z,U,ite_eq_right e]
    exact ENNReal.tendsto_ofReal_nhds_top.mpr (j _ (by tauto) (by tauto))
  have v : Tendsto (fun i => fullJet r₀ (A i) (T i)) f (𝓝 0) := by
    rw [← cubeJet_saturated r₀ m (A:=U) (fun _ _ _ => rfl)]
    refine ((cubeJet_cont r₀ m).continuousAt.tendsto.comp l).congr'
      (Eventually.of_forall fun i => ?_)
    dsimp only [Function.comp_apply]
    rw [← cubeJet_real]
    exact cubeJet_four r₀ m fun k u v => by simp [z,u,v]
  have e : Tendsto (fun i => (T i^2)⁻¹ • Full.remainder (r i) (T i) - fullJet r₀ (A i) (T i))
      f (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η y
    obtain ⟨c,u,k⟩ := full_estimate r₀ m (half_pos y)
    filter_upwards [small.eventually (Ioc_mem_nhdsGT u.1)] with i p
    rw [dist_zero_right]
    exact (k _ (h i) (r i) _ p).trans_lt (half_lt_self y)
  simpa only [sub_add_cancel,zero_add] using e.add v

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
