/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerSupport

/-! # Realized momentum sign and density on a prescribed chart -/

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

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {k : Preparation} {P : Measure Kinetic.Book} {g u₀ : Kinetic.State → ℝ}
  {j : Chart A X} {ξ : Zone k c 1}

theorem Formula.of_trace (a : ∀ᵐ z ∂P, Good A i z)
    (c : ∀ g : Kinetic.State → ℝ, Continuous g → Tally.Trace A σ P g (Tally.flux j ξ i σ g))
    (s : |σ| = 1) : Formula j ξ i σ P := by
  intro G m
  apply Tallies.borel _ m
  intro g l
  have e : Tally.marked A σ g =ᵐ[P] sum A σ g :=
    a.mono fun _ u => u.marked s fun _ _ => l.continuousAt
  exact Reads.of_flux l ⟨(c g l).integrable.congr e,
    (integral_congr_ae e.symm).trans (c g l).mean⟩

theorem Formula.realized {Y : SI.System W} (f : Formula j ξ i σ P)
    (a : ∀ᵐ z ∂P, Good A i z) (p : Process D Y i P) :
    ∀ᵐ z ∂P, ∀ t ∈ times A σ z, (travel z t).1 = t ∧
      0 < Gross.density ξ i (t,particleMomentum z t) ∧
      ∃ q ∈ angularCell, X q = particlePosition z t ∧
        0 < ‖Gross.normal X q‖ ∧
        0 < -σ * ⟪particleVelocity i z t,j.N q⟫ := by
  filter_upwards [a,f.positive,p.histories] with z h b w
  intro t m
  have u := (h.mem_times.mp m).1
  have v := (h.interior t u).2
  have e : (travel z t).1 = t :=
    (w.2.2.2.2.2.2.2 t u.1).trans (by rw [min_eq_left v.2.le,max_eq_right v.1.le])
  have k := b t m
  rw [e] at k
  exact ⟨e,k⟩

theorem prescribed (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (f : Set.range X ⊆ protectedSI v W w Λ) (bd : frontier A ⊆ X '' angularCell)
    (o : protectedSI v W w Λ ⊆ D) (p : Kinetic.Dynamics D r.system i P)
    (u : Turns A) (s : |σ| = 1) : Formula j x i σ P :=
  Formula.of_trace (good r h j.reg q p u)
    (fun _ c => Tally.surface_trace j r h reg q f bd o p s c) s

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
