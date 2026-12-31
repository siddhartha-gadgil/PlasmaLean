/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetRimPrices

/-! # A time-dependent electric coefficient across two independent angular layers -/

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


/-- At time t the active dipoles are linearized, while tritium and fast
helium retain their full exposures. No dependence on slots 3 or 5. -/
def wavePair (r : Physical d L hi α K) (t : ℝ) :=
  (-2:ℝ) • prediction r (α 0) (α 2) (α 1*t) (α 4*t)

theorem wavePair_zero (r : Physical d L hi α K) :
    wavePair r 0 = coefficient r (α 0) (α 2) := by
  rw [wavePair,mul_zero,mul_zero,prediction_zero,jet,smul_inv_smul₀ (by norm_num : (-2:ℝ) ≠ 0)]

theorem wavePair_electric (r : Physical d L hi α K) (p : b.Q ≤ L) (t : ℝ) :
    Onset.project (wavePair r t) = wavePair r t := by
  rw [wavePair,ordinary_pair,map_smul,extended_electric r p]

theorem wavePair_prices (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (q : 0 < δ) :
    let D := Sensor.rim v w Λ δ
    ∃ m > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t : ℝ,
      let U := wavePair r t
      m*(1+α 0+α 2)^2 ≤ totalPrice U ∧
      ∀ B : Set Space, D ⊆ B → ∀ e : Space, ‖e‖ = 1 →
        m*(1+(α 0+α 2)*‖rateRead d D e‖)^2 ≤ Sensor.price B e U := by
  intro D
  obtain ⟨m,j,k⟩ := extended_prices r₀ p q
  refine ⟨m,j,?_⟩
  intro α z K r t
  simp only [wavePair,ordinary_pair]
  exact k r _ _ _ (z 0) _ (z 2)

theorem pair_gap (r : Physical d L hi α K) (p : b.Q ≤ L) (t : ℝ) :
    ‖signature r t - wavePair r t‖ ≤
      2*‖divided r t - prediction r (α 0) (α 2) (α 1*t) (α 4*t)‖ := by
  rw [signature,← wavePair_electric r p t,← map_sub]
  refine (Relaxation.contraction electric_projection _).trans ?_
  rw [wavePair,show normalizedChange r t = (-2:ℝ) • divided r t from rfl,
    ← smul_sub,norm_smul,show ‖(-2:ℝ)‖ = 2 by norm_num]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
