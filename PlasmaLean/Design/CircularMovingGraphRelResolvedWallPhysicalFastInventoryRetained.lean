/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventorySpeed

/-! # Uniform storage error per elapsed second -/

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

variable {A : Set Space} {R K t T B D C : ℝ}

/-- Subtract the terminal stock before applying the balance law. The
one-sided loss bound then prices only the fraction of startup inventory
that could have converted by time t. -/
theorem Store.integrated {G V : ℝ → ℝ} (u : Store G V D) (r : Physical d L hi α K)
    (b₀ : 0 ≤ B) (d₀ : 0 ≤ D) (c₀ : 0 ≤ C) (e : η ∈ Icc (0:ℝ) T)
    (early : ∀ t ∈ Icc (0:ℝ) T, alphaEnergy v.a.p r.cells A t ≤ B*t*t)
    (late : ∀ s ∈ Ioo η 10, |power r A s - V s| ≤ C*η) (ht : t ∈ Icc 0 10) :
    alphaEnergy v.a.p r.cells A t ≤
      (∫ s in (0:ℝ)..t, birth r A s) + (B+3*D+C)*η*t := by
  rcases le_total t η with y|y
  · have g : 0 ≤ ∫ s in (0:ℝ)..t, birth r A s :=
      intervalIntegral.integral_nonneg ht.1 (fun z _ => birth_nonneg r A z)
    have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left y b₀) ht.1
    have p : 0 ≤ (3*D+C)*η*t := by have e₀ := e.1; have t₀ := ht.1; positivity
    linarith only [g,j,p,early t ⟨ht.1,y.trans e.2⟩]
  have k := integrate (G:=fun s => G s-G t) r (u.cont.sub continuousOn_const)
    (by simp) u.slope (fun a p => (u.change a p).sub_const _) late e.1 ⟨y,ht.2⟩
  have j := u.retain ⟨e.1,y⟩ ht.2
  have q := mul_le_mul_of_nonneg_left y (mul_nonneg b₀ e.1)
  have v : 0 ≤ (3*D+C)*η^2 := by positivity
  linarith only [k,j,q,v,early η e]

end Inventory
end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
