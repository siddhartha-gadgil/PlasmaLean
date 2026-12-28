/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityBank

/-! # Splitting regular control volumes for finitely many weak observables -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

open Pulse SheetRun
namespace Stability

open Cuts
open Bath.Burn.Retain
namespace Balancing


variable {f g : Reading} {W D Z : Set Space} {M N p r ε : ℝ} {K : Finset Reading}


def Proportional (D Z : Set Space) (p ε : ℝ) (f : Reading) :=
  ∀ t ∈ Retain.I, |mass Z f t - p*mass D f t| ≤ ε

theorem common (d : Regular D) (sub : D ⊆ W) (h : ∀ f ∈ K, LinearReading W f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ K, Track D f M := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert f K _ ih =>
    obtain ⟨M,u⟩ := h f (Finset.mem_insert_self ..) d sub
    obtain ⟨N,n,v⟩ := ih fun g j => h g (Finset.mem_insert_of_mem j)
    refine ⟨max M N,le_max_of_le_right n,?_⟩
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl|k
    · exact u.mono (le_max_left ..)
    exact (v g k).mono (le_max_right ..)

/-- Uniform over the entire closed time interval, with the chosen
set regular in the same sense as the parent volume. -/
theorem decompose (d : Regular D) (sub : D ⊆ W) (h : ∀ f ∈ K, LinearReading W f)
    (q : p ∈ Icc (0:ℝ) 1) (e : 0 < ε) :
    ∃ Z, Regular Z ∧ Z ⊆ D ∧ ∀ f ∈ K, Proportional D Z p ε f := by
  obtain ⟨M,a,b⟩ := common d sub h
  obtain ⟨r,hr,g⟩ := color (ι:=Index) a e q K (volume.real (thickening 3 D))
  obtain ⟨s,w,u⟩ := tiling d hr
  obtain ⟨T,_,v⟩ := g (f:=fun i f => mass (D ∩ box r i) f) w
    (fun i _ f k => (b f k).size r hr i) (fun i _ f k => (b f k).time r hr i)
  refine ⟨pieces D r T,pieces_regular d hr T,pieces_sub ..,?_⟩
  intro f k t ht
  have j := (b f k).int t ht
  rw [mass,mass,pieces_sum d hr T j,← pieces_all u d,pieces_sum d hr s j]
  exact v f k t ht

/-- Bounded time-dependent coefficients need no temporal regularity
of their own. This accommodates the quotient defining a cell mean. -/
structure Blended (W : Set Space) (f : Reading) : Prop where
  int : ∀ {D}, Regular D → D ⊆ W → ∀ t ∈ Retain.I, IntegrableOn (f t) D
  reduce : ∀ ε : ℝ, 0 < ε → ∃ K : Finset Reading, (∀ g ∈ K, LinearReading W g) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ {D Z : Set Space} {p : ℝ}, Regular D → D ⊆ W → Regular Z → Z ⊆ D →
      (∀ g ∈ K, Proportional D Z p δ g) → Proportional D Z p ε f

theorem LinearReading.blended (h : LinearReading W f) : Blended W f := by
  classical
  refine ⟨fun d s => ?_,fun ε e => ⟨{f},by intro g hg; rw [Finset.mem_singleton.mp hg]; exact h,ε,e,fun _ _ _ _ a =>
    a f (Finset.mem_singleton_self _)⟩⟩
  obtain ⟨_,k⟩ := h d s
  exact k.int

theorem Proportional.mono (h : Proportional D Z p M f) (a : M ≤ N) :
    Proportional D Z p N f := fun _ ht => (h _ ht).trans a

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
