/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityBlended

/-! # Simultaneous measurement splitting for the entire closed pulse -/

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


theorem reduce_many (h : ∀ f ∈ K, Blended W f) (e : 0 < ε) :
    ∃ L : Finset Reading, (∀ g ∈ L, LinearReading W g) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ {D Z : Set Space} {p : ℝ}, Regular D → D ⊆ W → Regular Z → Z ⊆ D →
      (∀ g ∈ L, Proportional D Z p δ g) → ∀ f ∈ K, Proportional D Z p ε f := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨∅,by simp,ε,e,by simp⟩
  | @insert f K _ ih =>
    obtain ⟨A,u,r,pr,v⟩ := (h f (Finset.mem_insert_self ..)).reduce _ e
    obtain ⟨B,w,s,ps,y⟩ := ih fun _ h₁ => h _ (Finset.mem_insert_of_mem h₁)
    refine ⟨A ∪ B,?_,min r s,lt_min pr ps,?_⟩
    · intro g hg
      rcases Finset.mem_union.mp hg with j|j
      · exact u g j
      exact w g j
    intro D Z p d sub z sl j g hg
    rcases Finset.mem_insert.mp hg with rfl|b
    · exact v d sub z sl (fun f k => (j f (Finset.mem_union_left _ k)).mono (min_le_left ..))
    exact y d sub z sl (fun f k => (j f (Finset.mem_union_right _ k)).mono (min_le_right ..)) g b

theorem partition (h : ∀ f ∈ K, Blended W f) (q : p ∈ Icc (0:ℝ) 1)
    (e : 0 < ε) (d : Regular D) (sub : D ⊆ W) :
    ∃ Z, Regular Z ∧ Z ⊆ D ∧ |volume.real Z - p*volume.real D| ≤ ε ∧
      ∀ f ∈ K, Proportional D Z p ε f := by
  classical
  let L := insert (fun _ _ => (1:ℝ)) K
  have v : ∀ f ∈ L, Blended W f := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|m
    · exact LinearReading.blended constant
    exact h f m
  obtain ⟨B,w,r,pr,u⟩ := reduce_many v e
  obtain ⟨Z,z,sl,j⟩ := decompose d sub w q pr
  have k := u d sub z sl j
  refine ⟨Z,z,sl,?_,fun _ hf => k _ (Finset.mem_insert_of_mem hf)⟩
  simpa only [mass,setIntegral_const,smul_eq_mul,mul_one] using
    k _ (Finset.mem_insert_self ..) 0 (show (0:ℝ) ∈ Retain.I by norm_num)

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
