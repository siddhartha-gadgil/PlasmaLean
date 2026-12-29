/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitRadius

/-! # From instantaneous active support to a bound on every active path segment -/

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


open Gross.Tree.Kinetic

namespace Orbit

variable {A D U : Set Space} {B : Space → Space} {k : Collar B}
    {K C P : ℝ} {i : Fin 4} {R : Measure Book} {r : Measurement d}

theorem extend_active {Z : Set Gross.Tree.Kinetic.State} (h : IsClosed Z)
    {a b : ℝ} (ab : a < b) {f : ℝ → Gross.Tree.Kinetic.State}
    (c : ContinuousOn f (Icc a b))
    (v : ∀ q : ℚ, (q:ℝ) ∈ Icc a b → f q ∈ Z) : MapsTo f (Icc a b) Z := by
  have u : MapsTo f (Ioo a b) Z := by
    intro t j
    have k := Ioo_mem_nhds j.1 j.2
    have l : ContinuousAt f t :=
      (c t (Ioo_subset_Icc_self j)).continuousAt (Icc_mem_nhds j.1 j.2)
    by_contra w
    have r := inter_mem k (l.preimage_mem_nhds (h.isOpen_compl.mem_nhds w))
    obtain ⟨x,⟨i,m⟩,q,rfl⟩ := (mem_closure_iff_nhds.mp (Rat.denseRange_cast t)) _ r
    exact m (v q (Ioo_subset_Icc_self i))
  have p := u.closure_of_continuousWithinAt fun t j =>
    (c t (by rwa [closure_Ioo ab.ne] at j)).mono Ioo_subset_Icc_self
  rwa [closure_Ioo ab.ne,h.closure_eq] at p

theorem positive_life (h : d.Preserved y r.cells)
    (o : expand Λ k.Ω ⊆ shieldInner v W w Λ)
    (m : Radius x i P) (g : Gross.Tree.Kinetic.Process D r.system i R) :
    ∀ᵐ z ∂R, (z first).1 < (z last).1 → Cap k (SI.light*Λ) z P := by
  have point (q : ℚ) :
      ∀ᵐ z ∂R, (q:ℝ) ∈ I → (q:ℝ) ∈ Icc (z first).1 (z last).1 →
        travel z q ∈ zoneCap k (SI.light*Λ) P := by
    by_cases u : (q:ℝ) ∈ I
    · exact (active_cap h o m g u).mono fun _ a _ => a
    exact ae_of_all _ fun _ j => (u j).elim
  filter_upwards [g.histories,ae_all_iff.mpr point] with z c a
  obtain ⟨t,v,_,_,_,w,_⟩ := c
  have j (s : Stamp) : (z s).1 ∈ I := by rw [← v]; exact (w _ s.property).1
  have l := Icc_subset_Icc (j first).1 (j last).2
  intro e
  exact extend_active (closed_zone k (SI.light*Λ) P) e (t.mono l) fun q i => a q (l i) i

end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
