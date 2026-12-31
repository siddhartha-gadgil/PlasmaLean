/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryCell

/-! # Physical radial inventories at every time -/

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


open Inventory

/-- One threshold works simultaneously on every radial reading, on both
sides of both transition layers, and throughout the closed pulse. -/
theorem Charged.Controlled.inventory (f : Charged.Controlled d L hi)
    (h : Chamber d L hi) (y : Isotropic d L hi Y) (e : 0 < η) :
    ∃ H > (0:ℝ), ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10,
    ∀ U : Total, ⇑U =ᵐ[Species.ν] ⇑(Y t) →
    ∀ i : Fin 6, i ≠ 5 → ∀ g : Space → ℝ, Continuous g → Invariant g →
      let D := fun z => Inventory.read i g (r.cells t z) - Inventory.read i g (atPoint U z)
      MemLp D 2 volume ∧
        (∫ z, D z ^ 2) ≤ η^2 * ∫ p, Inventory.test L i g p ^ 2 ∂Species.μ := by
  obtain ⟨H,j,k⟩ := f.radial h y e
  refine ⟨H,j,?_⟩
  intro α a l K r t ht U u i pi g c m
  obtain ⟨X,x₀,z⟩ := h.full y ht
  have w : X = U := Lp.ext (x₀.trans u.symm)
  subst X
  obtain ⟨m₀,k₀⟩ := k α a l r t ht _ (test_radial m L i)
    (test_zero pi L g) (test_mem c L i)
  have eq : Inventory.error r Y t (Inventory.test L i g) =ᵐ[volume] fun z =>
      Inventory.read i g (r.cells t z) - Inventory.read i g (atPoint U z) := by
    filter_upwards [Angular.fibers ((Lp.memLp _).ae_eq u.symm) z,
      RelFiber.curry_ae ENNReal.one_ne_top U, Measure.ae_ae_of_ae_prod u] with z j q v
    rw [← Inventory.diff i c (Inventory.square (r.traces.box t z)) j.1
      (r.traces.support t z) j.2]
    apply integral_congr_ae
    filter_upwards [q,v] with p q₀ v₀
    change atPoint U z p = U (z,p) at q₀
    rw [q₀,v₀]
  exact ⟨m₀.ae_eq eq,(integral_congr_ae (eq.symm.pow_const 2)).trans_le k₀⟩

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
