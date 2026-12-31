/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryCompare

/-! # All-time radial readings on the entire charged population -/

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


namespace Inventory

/-- Difference of the actual and limiting radial readings, with the actual
per-time phase representative and the limit in phase L². -/
def error {K : ℝ} (r : Physical d L hi α K) (Y : ℝ → RelJump.Square)
    (t : ℝ) (g : Species.Momentum → ℝ) (z : Space) :=
  ∫ p, (r.cells t z p - Y t (z,p))*g p ∂Species.μ

end Inventory

/-- One charged rate threshold works for all square-integrable radial
tests, including at launch and throughout the preparation collar. -/
theorem Charged.Controlled.radial (f : Charged.Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10,
    ∀ g : Species.Momentum → ℝ, Inventory.Radial g → (∀ q, g (5,q) = 0) →
      MemLp g 2 Species.μ →
        MemLp (Inventory.error r Y t g) 2 volume ∧
        (∫ z, Inventory.error r Y t g z ^ 2) ≤ η^2 * ∫ p, g p^2 ∂Species.μ := by
  obtain ⟨H,j,k⟩ := f.composite h y e
  refine ⟨H,j,?_⟩
  intro α a l K r t ht g gr v₀ u
  obtain ⟨X,b₀,eq⟩ := k α a l r t ht
  have p := d.profile.data
  have z := (spin_bound p a ht.1).mem.sub (scalar_mem p)
  obtain ⟨h₁,h₂⟩ := Inventory.comparison x _ _ α t rfl z b₀ gr v₀ u
  have i : Charged.moment (X - ⇑(Y t)) g =ᵐ[volume] Inventory.error r Y t g := by
    filter_upwards [eq] with z e
    apply integral_congr_ae
    filter_upwards [e] with p e₁
    rw [Pi.sub_apply,e₁]
  exact ⟨h₁.ae_eq i,(integral_congr_ae (i.symm.pow_const 2)).trans_le h₂⟩

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
