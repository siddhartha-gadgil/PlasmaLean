/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositePower

/-! # Accuracy with the nonlinear correction and after it decays -/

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
variable {B : ℝ} {g : Cell → ℝ}

def Energy (a : Space → Cell) (U A Z : Total)
    (t η C : ℝ) (g : Cell → ℝ) :=
  Across (fun z =>
    g (a z) - g (atPoint U z) - (g (atPoint A z) - g (atPoint Z z))) (min t η * C) ∧
  (η ≤ t → Across (fun z => g (a z) - g (atPoint U z)) (η * C))

theorem PulseRead.energy (m : PulseRead b L g) (p : 0 < B) :
    ∃ C > (0:ℝ), ∀ {α K} {r : Physical d L hi α K} {Y t η X U A Z},
    0 ≤ t → 0 ≤ η → Comparison r Y t η B X U A Z → (η ≤ t → Along X U (η*B)) →
      Energy (r.cells t) U A Z t η C g := by
  obtain ⟨D,q,l⟩ := m
  refine ⟨2*D*B+1,by positivity,?_⟩
  intro α K r Y t η X U A Z pt pe j k
  have u := le_min pt pe
  have w₀ : 0 ≤ 2 * (D*(min t η*B)) := by positivity
  have v : 2*(D*(min t η*B)) ≤ min t η * (2*D*B+1) :=
    by nlinarith only [u]
  constructor
  · rcases j.pairs with ⟨_,w,y⟩|⟨w,y⟩
    · have c := (l j.vessel j.free w).sub (l j.core j.launch y)
      apply (c.mono w₀ v).congr
      filter_upwards [j.actual] with z e
      rw [Pi.sub_apply,e]; abel
    have c := (l j.vessel j.core w).sub (l j.free j.launch y)
    apply (c.mono w₀ v).congr
    filter_upwards [j.actual] with z e
    rw [Pi.sub_apply,e]
  intro a
  have q : 0 ≤ D*(η*B) := by positivity
  have e : D*(η*B) ≤ η * (2*D*B+1) := by nlinarith only [q,pe]
  apply ((l j.vessel j.core (k a)).mono q e).congr
  filter_upwards [j.actual] with z h
  rw [h]

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
