/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullDrift

/-! # Strong continuity on the compact cube of angular exposures -/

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

namespace Full
variable {A : Fin 6 → ℝ≥0∞} {k : Mode}
theorem modal_cont (G : Mode → Species.Phase → ℝ)
    (g : ∀ k, MemLp (G k) 2 Species.ν)
    (V : (Fin 6 → ℝ≥0∞) → Species.Phase → ℝ)
    (v : ∀ A, MemLp (V A) 2 Species.ν)
    (h : ∀ A z, z.2.2 ≠ 0 → V A z = ∑ k, attenuate A k z.2 * G k z) :
    Continuous (fun A => pack (V A)) := by
  let P A k := (mask A k).transform (pack (G k))
  have i (A : Fin 6 → ℝ≥0∞) : pack (V A) = ∑ k, P A k := by
    apply Lp.ext
    have w : ∀ᵐ z ∂Species.ν, ∀ k, P A k z = attenuate A k z.2 * G k z := by
      apply ae_all_iff.mpr
      intro k
      filter_upwards [(mask A k).ae (pack (G k)),pack_ae (g k)] with z n m
      exact n.trans (congrArg (attenuate A k z.2 * ·) m)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (P A),w,pack_ae (v A),Angular.ae_polar]
      with z n j i l
    rw [i,h A z l,n,Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => (j k).symm
  simp_rw [i]
  rw [continuous_iff_continuousAt]
  intro A
  apply tendsto_finsetSum
  intro k _
  exact Spectrum.transform_limit (fun A => mask A k) (mask A k)
    (fun z => (attenuate_cont k z).continuousAt) _

theorem state_cont (d : Loaded b W S w Λ) : Continuous (fun A => pack (state d A)) :=
  modal_cont _ (fun k => (modal_test d k).mem) _ (fun A => (state_test d A).mem)
    fun _ _ _ => rfl

theorem stream_cont (d : Loaded b W S w Λ) :
    Continuous (fun A => pack (transport d (state d A))) :=
  modal_cont (fun k => transport d (modal d k))
    (fun k => (modal_test d k).advect_mem _ continuous_zero (magnet_cont d)) _
    (fun A => (state_test d A).advect_mem _ continuous_zero (magnet_cont d)) (stream d)

end Full
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
