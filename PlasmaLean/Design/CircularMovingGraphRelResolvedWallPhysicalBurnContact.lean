/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalBurnFamily
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalExp
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveLimit

/-! # Common first-contact law at arbitrarily fast scattering -/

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

namespace Fast
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint

open Occupation.Variable Orbit

theorem guard_eventually (ε K L δ l : ℝ) :
    ∀ᶠ α : Fin 6 → ℝ in atTop, Guard ε K L δ l α := by
  unfold Guard
  rw [Filter.eventually_all]
  intro i
  filter_upwards [eventually_ge_atTop (fun _ : Fin 6 =>
    WallDiffusion.expPrice i L δ (capForce ε K i) l)] with α j
  exact j _

/-- Thermal contact statistics use the selected realization of the
same four path laws, for all targets with the chosen positive gap. -/
def Contact (r : Physical d L hi α K) (δ l : ℝ) :=
  ∃ Q : Fin 4 → Measure Book,
    (∀ i, ∃ B, WeakSDE (domain b.R Λ) r.system i (Q i) B) ∧
    ∀ U : Set Space, (∀ x ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist x z) →
      impact Q U (count x J ε w Λ S) ≤ 18 * Real.exp (-l / 2) ∧
      (IsClosed U → WallArrival.specific Q U (count x J ε w Λ S) ≤
        Fusion.keV * L * (18 * Real.exp (-l / 2)))

theorem Chamber.contact (g : Chamber d L hi)
    {δ l : ℝ} (p : 0 < δ) (a : 1 ≤ l) (m : 240 * WallBirth.bound b.P ≤ l) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ α : Fin 6 → ℝ in atTop,
      ∃ r : Physical d L hi α K, Contact r δ l := by
  obtain ⟨H,h,K,k,o⟩ := g.laws
  refine ⟨K,k,?_⟩
  filter_upwards [eventually_ge_atTop (fun _ : Fin 6 => H),guard_eventually ε K L δ l]
    with α n f
  obtain ⟨r,Q,i⟩ := o α (fun j => h.le.trans (n j)) (fun j _ => n j)
  have q : ∀ j, Process (domain b.R Λ) r.system j (Q j) :=
    fun j => (i j).choose_spec.toProcess
  exact ⟨r,Q,i,fun _ s => ⟨r.exp_visits g.room.le (regular ..) q k a m f p s,
    fun c => r.exp_joules g.room.le (regular ..) q k a m f p c s⟩⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
