/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFirstFluxFaceLaw

/-! # Measured right derivatives for all species and both plasma cuts -/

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
variable {lo hi k : ℝ}
  (p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ)

include p in
theorem both_faces (g : 0 < Λ) (q : 0 < k) (n : ∀ i, 0 ≤ α i) :
    FaceLaw r k ((SI.light*Λ)^2 * (innerFace d).area) 0.1 (firstBody d (SI.light*Λ)) ∧
    FaceLaw r k ((SI.light*Λ)^2 * (outerFace d).area) 0.9 (secondBody d (SI.light*Λ)) := by
  obtain ⟨i,o⟩ := regular_pair p.labels.cuts
  have e := mul_pos Spatial.light_pos g
  have pi := mul_pos (pow_pos e 2) (innerFace d).area_pos
  have po := mul_pos (pow_pos e 2) (outerFace d).area_pos
  have f := first_interface d e
  have l := second_interface d e
  refine ⟨⟨pi,perArea_zero r k _ _,?_⟩,⟨po,perArea_zero r k _ _,?_⟩⟩
  · intro j w a c
    obtain ⟨u,h⟩ := slot r n j
    have b := abundance_metered r (h.phase 0)
    exact perArea_slope r h q i.op.measurableSet pi
      ((innerFace d).scaled_derivative x f j e i (by norm_num) (b.first f.op)
        (physical_speed r h) a c)
  intro j w a c
  obtain ⟨u,h⟩ := slot r n j
  have b := abundance_metered r (h.phase 0)
  exact perArea_slope r h q o.op.measurableSet po
    ((outerFace d).scaled_derivative x l j e o (by norm_num) b.second
      (physical_speed r h) a c)

end FirstFlux

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
