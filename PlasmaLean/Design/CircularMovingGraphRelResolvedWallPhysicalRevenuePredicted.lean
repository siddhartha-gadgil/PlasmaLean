/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeSpectra
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryRate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveRateRead

/-! # A joint error bound for the charged inventory and the six sources -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}

/-- Compare the measured charged moments and the complete nonlinear source
with one fixed radial evolution. The two nonradial terms are evaluated
separately before taking the difference of the nonlinear functions. -/
def Predicted (r : Physical d L hi α K) (Y : ℝ → RelJump.Square) (η B C D : ℝ) :=
  ∀ t ∈ Icc (0 : ℝ) 10,
    (∀ g : Species.Momentum → ℝ, Inventory.Radial g → (∀ q, g (5,q) = 0) →
      MemLp g 2 Species.μ → MemLp (Inventory.error r Y t g) 2 volume ∧
      (∫ z, Inventory.error r Y t g z ^ 2) ≤
        (min t η * B) ^ 2 * ∫ p, g p ^ 2 ∂Species.μ) ∧
    ∃ U A Z : Total, ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧
      ⇑A =ᵐ[Species.ν] spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t ∧
      ⇑Z =ᵐ[Species.ν] radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) ∧
      Spectra (r.cells t) U A Z t η C (rawLaw v.a.p b.P) ∧
      Spectra (r.cells t) U A Z t η D (Fast.fusion v.a.p b.P)

theorem Controlled.predict (c : Controlled d L hi) (h : Chamber d L hi)
    (e : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ H > (0 : ℝ), ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D > (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), Predicted r Y η B C D := by
  obtain ⟨H,j,B,k,g⟩ := c.radial_rate h y
  obtain ⟨T,_,C,m,D,n,l⟩ := c.spectra h e y
  refine ⟨max H T,lt_max_of_lt_left j,B,k,C,m,D,n,?_⟩
  intro η u α p z K r t w
  exact ⟨g η u α p (fun i b => (div_le_div_of_nonneg_right (le_max_left ..)
    (sq_nonneg η)).trans (z i b)) r t w,
    l η u α p (fun i b => (div_le_div_of_nonneg_right (le_max_right ..)
      (sq_nonneg η)).trans (z i b)) r t w⟩

end Fast.Charged

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
