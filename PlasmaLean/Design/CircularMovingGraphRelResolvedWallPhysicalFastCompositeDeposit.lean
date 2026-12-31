/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeSensor
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeEnergy

/-! # Absence of a launch heat correction at every position -/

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

namespace Charged
variable {A Z : Total} {t : ℝ}

theorem deposit_read (b : Family J x (Spatial.chargeUnit ε) M 10) (L : ℝ) :
    PulseRead b L (Operation.deposit v.a.p) := by
  let m := Operation.witness b.box L
  exact (power_blind m v.a.p).meter (Stability.gatedAlpha_lip m v.a.p)
    (fun {_} c => Stability.gatedAlpha_eq (Operation.cover c) v.a.p)

theorem empty_deposit {U : Cell} (h : ∀ᵐ p : Space, U (4,p) = 0) :
    Operation.deposit v.a.p U = 0 := by
  rw [Operation.deposit_formula]
  have i : (∫ p, Window.alphaGate p * U (4,p) * shellK Collision.A p) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h] with p j
    rw [j,mul_zero,zero_mul]
    rfl
  rw [i,mul_zero,mul_zero]

theorem no_launch_heat (x : Zone v.a c 1) (e : ℝ) (D : Data)
    (a : ⇑A =ᵐ[Species.ν] spin x e D α t) (q : ⇑Z =ᵐ[Species.ν] radialSeed x e D) :
    ∀ᵐ z : Space, Operation.deposit v.a.p (atPoint A z) = 0 ∧
      Operation.deposit v.a.p (atPoint Z z) = 0 := by
  filter_upwards [Measure.ae_ae_of_ae_prod a,Measure.ae_ae_of_ae_prod q,
    RelFiber.curry_ae ENNReal.one_ne_top A,RelFiber.curry_ae ENNReal.one_ne_top Z]
    with z j k l m
  have h (p : Space) (i : Mode) : piece x e D i 4 z p = 0 :=
    part_zero (fun _ _ => rfl) _
  constructor
  · apply empty_deposit
    filter_upwards [species_ae (l.trans j) (4:Fin 6)] with p u
    change atPoint A z (4,p) = spin x e D α t (z,4,p) at u
    rw [u,spin,Angular.angular,limitTrace,Angular.evolve]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (h p i)
  apply empty_deposit
  filter_upwards [species_ae (m.trans k) (4:Fin 6)] with p u
  exact u.trans (h p .scalar)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
