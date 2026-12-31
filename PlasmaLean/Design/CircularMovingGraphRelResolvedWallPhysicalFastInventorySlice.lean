/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryRetention

/-! # The radial reaction bounds the change of fast-ion energy -/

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

variable {A : Set Space} {R K t : ℝ} {V : RelJump.Square}

/-- Interpret a radial derivative using any total representative on the phase box. -/
def ReactionSlice (b : Family J x (Spatial.chargeUnit ε) M 10)
    (L : ℝ) (X V : RelJump.Square) : Prop :=
  ∃ U : Total, ⇑U =ᵐ[Species.ν] ⇑X ∧
  ∀ᵐ z, Packed b.P (b.P.A+10*b.N) L (atPoint U z) ∧
    ∀ᵐ p ∂Species.μ, V (z,p) = rawLaw v.a.p b.P (atPoint U z) p

theorem reaction_derivative (h : Chamber d L hi) (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ V : ℝ → RelJump.Square, ContinuousOn V (Ioo (0:ℝ) 10) ∧
      ∀ t ∈ Ioo (0:ℝ) 10, HasDerivAt Y (V t) t ∧ ReactionSlice b L (Y t) (V t) := by
  obtain ⟨V,j,k⟩ := h.uncut f y
  obtain ⟨a⟩ := b.source F hi
  refine ⟨V,j,?_⟩
  intro t u
  obtain ⟨z,U,m,_,w⟩ := k _ u
  refine ⟨z,U,m,?_⟩
  filter_upwards [w] with z q
  exact ⟨⟨b.box,q.1.mono (add_le_add_right (mul_le_mul_of_nonneg_right u.2.le
    a.safe.growth) _),q.2.1,q.2.2.1⟩,q.2.2.2⟩

theorem ReactionSlice.moment {X : RelJump.Square}
    (h : ReactionSlice b L X V) (n : Reaches b.P L R) :
    ∀ᵐ z, -3 * Charged.moment X (heat R) z ≤ Charged.moment V (heat R) z ∧
      Charged.moment V (heat R) z ≤ 2636.4 := by
  obtain ⟨U,e,j⟩ := h
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top U,Measure.ae_ae_of_ae_prod e,j]
    with z e₀ e₁ w
  have m : Charged.moment X (heat R) z =
      ∫ u, atPoint U z u * heat R u ∂Species.μ := by
    apply integral_congr_ae
    filter_upwards [e₀,e₁] with u p k
    change atPoint U z u = U (z,u) at p
    rw [p,k]
  have g : Charged.moment V (heat R) z =
      Operation.produced v.a.p b.P (atPoint U z) - Operation.deposit v.a.p (atPoint U z) := by
    refine Eq.trans ?_ (n.balance v.a.p w.1).2
    apply integral_congr_ae
    filter_upwards [w.2] with u p
    rw [p]
  rw [m,g]
  constructor
  · linarith only [deposited_le v.a.p w.1 n.1,
      ((Operation.produced_meter v.a.p b.box).bound _ w.1).1]
  linarith only [produced_le v.a.p w.1 b.compatible.2.2.2.1,
    ((Operation.deposit_meter v.a.p b.box).bound _ w.1).1]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
