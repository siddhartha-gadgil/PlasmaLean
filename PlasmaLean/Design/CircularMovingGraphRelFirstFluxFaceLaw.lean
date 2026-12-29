/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxOutflow

/-! # Six-species cumulative flux per square metre at both physical launch faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute

open Rel.Transfer Rel.Kernel.Local Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Real

namespace FirstFlux

open ReactionLaw PlasmaLean.Contract

open scoped Interval

variable {T H M K : ℝ} {W B D : Set Space}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

variable {τ β c ε : ℝ} {d : Device τ β}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)
variable {k δ area : ℝ} {i : Fin 6} {w : Space → ℝ}

def perArea (k area : ℝ) (D : Set Space) (i : Fin 6) (w : Space → ℝ) (t : ℝ) :=
  outflow r k D i w t / (k^2 * area)

structure FaceLaw (k area δ : ℝ) (D : Set Space) : Prop where
  positive : 0 < area
  initial : ∀ i w, perArea r k area D i w 0 = 0
  slope : ∀ i w, Radial w → ContDiff ℝ ∞ w →
    HasDerivWithinAt (perArea r k area D i w)
      (10^20*SI.light*δ/k * (moment x i w/4)) (Ici 0) 0

theorem perArea_zero (k area : ℝ) (D : Set Space) (i : Fin 6) (w : Space → ℝ) :
    perArea r k area D i w 0 = 0 := by
  simp [perArea,outflow,exported]

theorem perArea_slope {u : Capped W}
    (a : Gross.Tree.Kinetic.Joint.Daughter u d.a.p P r.cells i (slotForce r.system i) (α i))
    (q : 0 < k) (m : MeasurableSet D) (h : 0 < area)
    (s : HasDerivWithinAt (release D u w)
      (10^20*δ * SI.light * area * (moment x i w / 4)) (Ici 0) 0) :
    HasDerivWithinAt (perArea r k area D i w)
      (10^20*SI.light*δ/k * (moment x i w/4)) (Ici 0) 0 := by
  have y := (right_scale q (outflow_eq r a q m w) s).div_const (k^2*area)
  have j : k * (10^20*δ * SI.light * area * (moment x i w / 4)) / (k^2*area) =
      10^20*SI.light*δ/k * (moment x i w/4) := by field_simp
  rw [j] at y
  exact y

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
