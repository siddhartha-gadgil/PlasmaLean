/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedReaction

/-! # Separating fuel removals and daughter births from the other source channels -/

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

open Rel.Kernel.Local

/-- Signed two-body source only. It subtracts D and T consumption and
adds the fast helium and neutron birth spectra, before helium slowdown. -/
def fusion (a : Calibrated) (P : Parameters) (u : Cell) (y : Species.Momentum) :=
  rawGate a u * Reaction.physical P (fun p => u (0,p)) (fun p => u (1,p)) y

namespace Charged
variable {a : Calibrated} {P : Parameters} {m : Sensors} {V U : Cell}

theorem erase_cell (X : Total) :
    ∀ᵐ z, SameGas (atPoint (erase X) z) (atPoint X z) := by
  filter_upwards [RelFiber.curry_ae ENNReal.one_ne_top (erase X),RelFiber.curry_ae ENNReal.one_ne_top X,
    Measure.ae_ae_of_ae_prod (erase_eq X)] with z w i j
  filter_upwards [w,i,j] with y r p u h
  rw [ite_eq_right h] at u
  exact r.trans (u.trans p.symm)

theorem fusion_cell (v : SameGas V U)
    (i : Box m.v.M U) (j : Ceiling fuels P.A U)
    (g : ∀ᵐ p ∂Species.μ, m.v.χ p.2 * U p = U p) (t : ℝ) :
    ∀ᵐ y ∂Species.μ, Mild.reaction P (m.theta a) t V y - P.loss * V y = fusion a P U y := by
  have h : activated P (Or.inl rfl) (m.theta a) t V =
      activated P (Or.inl rfl) (m.theta a) t U := by
    rw [activated,activated,v.signed_reaction P]
    exact congrArg (fun r : ℝ => r • raw P (Or.inl rfl) U) (v.gate m.v a t)
  have q : Mild.reaction P (m.theta a) t V - P.loss • V =
      Mild.reaction P (m.theta a) t U - P.loss • U := by
    unfold Mild.reaction Reaction.shifted
    rw [h]; abel

  have k : (m.theta a).value t U = rawGate a U :=
    (m.v.physicalGate_eq a t i).trans (m.raw_gate a i g)
  let G := Mild.reaction P (m.theta a)
  have r : ⇑(G t V) - P.loss • ⇑V =ᵐ[Species.μ] ⇑(G t U) - P.loss • ⇑U := by
    refine ((Lp.coeFn_sub (G t V) (P.loss • V)).trans
      (EventuallyEq.rfl.sub (Lp.coeFn_smul ..))).symm.trans ?_
    change G t V - P.loss • V = G t U - P.loss • U at q
    rw [q]
    exact (Lp.coeFn_sub ..).trans (EventuallyEq.rfl.sub (Lp.coeFn_smul ..))
  filter_upwards [r,reaction_exact P (m.theta a) j le_rfl t] with y v w
  change Mild.reaction P (m.theta a) t V y - P.loss * V y =
    Mild.reaction P (m.theta a) t U y - P.loss * U y at v
  rw [v,w,k,add_sub_cancel_left,fusion]

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
