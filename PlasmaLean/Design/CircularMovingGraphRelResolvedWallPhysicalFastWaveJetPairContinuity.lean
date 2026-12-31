/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetTransitionLaunch

/-! # Strong continuity of the two-channel spectrum up to infinite exposure -/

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

variable {β₀ : Fin 6 → ℝ} (r₀ : Physical d L hi β₀ K₀)

theorem pair_continuous (hL : b.Q ≤ L)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (f : ι → Spectrum)
    (pure : ∀ i, (f i).lost = ∅)
    (finite : ∀ j ∉ a.lost, Tendsto (fun i => (f i).k j) l (𝓝 (a.k j)))
    (lost : ∀ j ∈ a.lost, Tendsto (fun i => (f i).k j) l atTop) :
    Tendsto (fun i => responseAt r₀ (f i)) l (𝓝 (responseAt r₀ a)) := by
  rw [tendsto_iff_seq_tendsto]
  intro z p
  let y := fun n : ℕ => (n:ℝ)+1
  let α := fun n i => (f (z n)).k i * y n
  have py (n : ℕ) : 0 < y n := by unfold y; positivity
  have g (i : Fin 6) : (fun n => α n i/y n) = (fun j => (f j).k i) ∘ z :=
    funext fun n => mul_div_cancel_right₀ _ (py n).ne'
  have tr : Track a y α := {
    py := py
    pos := fun n i => mul_nonneg ((f (z n)).pos _) (py n).le
    high := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    finite := fun i u => by rw [g]; exact (finite i u).comp p
    diverge := fun i u => by rw [g]; exact (lost i u).comp p }
  refine (tr.response r₀ hL).congr' (Eventually.of_forall fun n => ?_)
  have eq : Spectrum.atTime (α n) (y n)⁻¹ = f (z n) := by
    have b : (fun i => α n i * (y n)⁻¹) = (f (z n)).k :=
      funext fun i => by rw [← div_eq_mul_inv]; exact congrFun (g i) n
    have k := pure (z n)
    rw [Spectrum.atTime,b]
    generalize f (z n) = v at *
    rcases v with ⟨w,s,p,r⟩
    change s = ∅ at k
    subst s
    have i : (fun j => max 0 (w j)) = w := funext fun j => max_eq_right (p j)
    simp only [Spectrum.finite,i]
  rw [eq]
  rfl
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
