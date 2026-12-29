/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactMeasurable

/-! # First-hit heat and counts on a physical protected region -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
open Crossing
variable (r : Measurement d)
variable {P : Fin 4 → Measure Gross.Tree.Kinetic.Book}
variable {K : ℝ} (h : d.Preserved y r.cells) (j : ExactFields r K)
  (g : ∀ i, Gross.Tree.Kinetic.Dynamics D r.system i (P i))

structure BoundaryBudget (P : Fin 4 → Measure Gross.Tree.Kinetic.Book)
    (A : Set Space) (frac joules : ℝ) : Prop where
  law : ∀ i, Grazing.Complete (P i) i A
  counts : ∀ j, P (position j) (Grazing.departures A) ≤
    ENNReal.ofReal (frac/2) * P (position j) (residents A 0)
  heat : (∑ i, ∫⁻ z, Grazing.exitEnergy i A z ∂P i) ≤
    ENNReal.ofReal (joules/2) * P (position .electron) (residents A 0)

include h j g

theorem contact_complete (a : Cuts.Regular A) (b : Grazing.Along A)
    (q : closure A ⊆ protectedSI v W w Λ) (i : Fin 4) :
    Grazing.Complete (P i) i A :=
  Grazing.complete (g i) (r.grazing_null h a b q (g i)) a protectedSI_open q
    (r.protected_electric j)

theorem contact_bound (a : Cuts.Regular A) (b : Grazing.Along A)
    (q : closure A ⊆ protectedSI v W w Λ) (z : HeatBudget P A joules)
    (l : ∀ j, ExteriorBudget (P (position j)) A frac) :
    BoundaryBudget P A frac joules := by
  have x := r.contact_complete h j g a b q
  refine ⟨x,fun i => (x _).count.trans_le (l i),?_⟩
  exact (Finset.sum_congr rfl (fun i _ => (x i).joules)).trans_le z

theorem contact_marked (e : EmbeddedTorus R Z) (k : Bornology.IsBounded (core R Z))
    (n : (core R Z).Nonempty)
    (q : expand Λ (closure (core R Z)) ⊆ shieldInner v W w Λ)
    (z : HeatBudget P (Gross.region (core R Z) (SI.light*Λ)) joules ∧
      ∀ j, ExteriorBudget (P (position j)) (Gross.region (core R Z) (SI.light*Λ)) frac) :
    BoundaryBudget P (Gross.region (core R Z) (SI.light*Λ)) frac joules := by
  let C := SI.light*Λ
  have p : 0 < C := mul_pos light_pos d.length
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero C p.ne'
  have b : closure (H '' core R Z) ⊆ protectedSI v W w Λ := by
    rw [← H.image_closure]
    exact physical_region d.length q
  have m : Cuts.Regular (Gross.region (core R Z) C) := by
    have w := Gross.regular 0 p (regular_core e k.isCompact_closure)
    have a : Gross.resize 0 C = (fun x : Space => C • x) := by funext x; simp [Gross.resize]
    rwa [a] at w
  exact r.contact_bound h j g m (Grazing.scaled (Grazing.torus e k.isCompact_closure n) p)
    b z.1 z.2

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
