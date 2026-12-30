/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerRescale

/-! # Every actual intersection is interior and transverse almost surely -/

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
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t : ℝ} {f : ℝ → Space} {v₀ : Space}

/-- All contact times, including possible contacts that have no
prescribed orientation. -/
def hits (A : Set Space) (z : Kinetic.Book) :=
  I ∩ particlePosition z ⁻¹' frontier A

/-- The almost sure properties used to identify the grid counts. -/
structure Good (A : Set Space) (i : Fin 4) (z : Kinetic.Book) : Prop where
  cont : ContinuousOn (travel z) I
  off : ∀ q : Kinetic.Stamp, particlePosition z (Kinetic.instant q) ∉ frontier A
  interior : ∀ t ∈ hits A z, t ∈ Ioo (0:ℝ) 10 ∧ t ∈ Ioo (z first).1 (z last).1
  velocity : ∀ t ∈ hits A z, HasDerivAt (particlePosition z) (particleVelocity i z t) t
  transverse : ∀ t ∈ hits A z, ¬Tangent A t (particlePosition z t) (particleVelocity i z t)
  turns : ∀ t ∈ hits A z, Out A (particlePosition z) t ∨ Inward A (particlePosition z) t

theorem good (r : Measurement d) (h : d.Preserved y r.cells)
    (a : Cuts.Regular A) (q : closure A ⊆ protectedSI v W w Λ)
    (p : Kinetic.Dynamics D r.system i P) (u : Turns A) :
    ∀ᵐ z ∂P, Good A i z := by
  filter_upwards [no_tangencies r h a q p.toProcess,avoid_grid a p.toProcess,p.motion,
    p.toProcess.histories] with z n b m g
  have t₀ : (z first).2.1 ∉ frontier A := by
    have e := b first
    rwa [particlePosition,g.2.1] at e
  have t₁ : (z last).2.1 ∉ frontier A := by
    have e := b last
    rwa [particlePosition,g.2.1] at e
  have l (t : ℝ) (w : t ∈ hits A z) :
      t ∈ Ioo (0:ℝ) 10 ∧ t ∈ Ioo (z first).1 (z last).1 := by
    have a₀ : (z first).1 < t := by
      by_contra! c
      have e : particlePosition z t = (z first).2.1 := by
        rw [particlePosition,g.2.2.2.1 t ⟨w.1.1,c⟩]
      exact t₀ (e ▸ (show particlePosition z t ∈ frontier A from w.2))
    have a₁ : t < (z last).1 := by
      by_contra! c
      have e : particlePosition z t = (z last).2.1 := by
        rw [particlePosition,g.2.2.2.2.1 t ⟨c,w.1.2⟩]
      exact t₁ (e ▸ (show particlePosition z t ∈ frontier A from w.2))
    have i : t ≠ 0 := by
      rintro rfl
      exact (show particlePosition z 0 ∉ frontier A by simpa using b first) w.2
    have j : t ≠ 10 := by
      rintro rfl
      exact (show particlePosition z 10 ∉ frontier A by simpa using b last) w.2
    exact ⟨⟨lt_of_le_of_ne w.1.1 i.symm,lt_of_le_of_ne w.1.2 j⟩,a₀,a₁⟩
  have j (t : ℝ) (w : t ∈ hits A z) :
      HasDerivAt (particlePosition z) (particleVelocity i z t) t :=
    (m.velocity t (Ioo_subset_Icc_self (l t w).2)).hasDerivAt
      (Icc_mem_nhds (l t w).2.1 (l t w).2.2)
  have k (t : ℝ) (w : t ∈ hits A z) :
      ¬Tangent A t (particlePosition z t) (particleVelocity i z t) :=
    fun y => n ⟨t,(l t w).1,(l t w).2,_,j t w,y⟩
  exact ⟨g.1,b,l,j,k,fun t w => u (j t w) w.2 (k t w)⟩

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
