/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryThin
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeBurn
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeHeat

/-! # Power readings on the same radial solution through every time -/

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


/-- A single radial reference for all kinetic powers. The four event
terms have a launch correction, whereas the deposition error has none. -/
def PowerForecast (r : Physical d L hi α K) (Y : ℝ → RelJump.Square) (η C D : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 10, ∃ U A Z : Total,
        ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧
        ⇑A =ᵐ[Species.ν] spin x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) α t ∧
        ⇑Z =ᵐ[Species.ν] radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) ∧
        Energy (r.cells t) U A Z t η C (Operation.events v.a.p b.P) ∧
        Energy (r.cells t) U A Z t η C (Operation.lossK v.a.p b.P) ∧
        Energy (r.cells t) U A Z t η C (Operation.produced v.a.p b.P) ∧
        Energy (r.cells t) U A Z t η C (fun u => Rel.Q * Operation.events v.a.p b.P u +
          Operation.lossK v.a.p b.P u - Operation.produced v.a.p b.P u) ∧
        Across (fun z => Operation.deposit v.a.p (r.cells t z) -
          Operation.deposit v.a.p (atPoint U z)) (min t η * D)

theorem Controlled.power_forecast (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∃ D > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), PowerForecast r Y η C D := by
  obtain ⟨A,a,C,g,p⟩ := c.power_rate h f y
  obtain ⟨B,_,D,u,j⟩ := c.deposit_rate h y
  refine ⟨max A B,a.trans_le (le_max_left ..),C,g,D,u,?_⟩
  intro η e α n k K r t ht
  obtain ⟨U,X,Z,v,q,l,w₀,w₁,w₂,w₃⟩ :=
    p η e α n (fun i b => (div_le_div_of_nonneg_right (le_max_left ..)
      (sq_nonneg η)).trans (k i b)) r t ht
  obtain ⟨V,a₁,z⟩ :=
    j η e α n (fun i b => (div_le_div_of_nonneg_right (le_max_right ..)
      (sq_nonneg η)).trans (k i b)) r t ht
  have same : V = U := Lp.ext (a₁.trans v.symm)
  subst V
  exact ⟨U,X,Z,v,q,l,w₀,w₁,w₂,w₃,z⟩

end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
