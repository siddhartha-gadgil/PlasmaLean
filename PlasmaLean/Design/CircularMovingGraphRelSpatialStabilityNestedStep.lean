/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySignalsSI

/-! # Recursive selection with strict inventory slack -/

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


variable {D Z W X : Set Space} {M α β ε : ℝ} {K : Finset Reading}


/-- Each signed shortfall has a strictly negative integral on an
anchor cut. Only the sign and uniformity in time are retained in the
induction. The amount of slack can approach zero. -/
def Strict (D : Set Space) (K : Finset Reading) :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ f ∈ K, ∀ t ∈ Retain.I, mass D f t ≤ -γ

structure Anchor (W : Set Space) (K : Finset Reading) (D : Set Space) : Prop where
  reg : Regular D
  sub : D ⊆ W
  pos : 0 < volume.real D
  margin : Strict D K

theorem advance (h : Anchor W K D) (b : ∀ f ∈ K, Blended W f)
    (a : α ∈ Ioo (0:ℝ) 1) (c : β ∈ Ioo α 1) :
    ∃ Z, Anchor W K Z ∧ Z ⊆ D ∧
      α*volume.real D ≤ volume.real Z ∧ volume.real Z ≤ β*volume.real D := by
  obtain ⟨γ,p,g⟩ := h.margin
  let u := (α+β)/2
  have m : α < u := by unfold u; linarith [c.1]
  have n : u < β := by unfold u; linarith [c.1]
  have v := a.1.trans m
  have w := mul_pos (sub_pos.mpr n) h.pos
  obtain ⟨Z,d,s,i,j⟩ := partition b ⟨v.le,(n.trans c.2).le⟩ (lt_min w (half_pos (mul_pos v p)))
    h.reg h.sub
  have k := abs_le.mp (i.trans (min_le_left ..))
  have l : α*volume.real D ≤ volume.real Z := by unfold u at k; linarith only [k.1]
  refine ⟨Z,⟨d,s.trans h.sub,(mul_pos a.1 h.pos).trans_le l,?_⟩,s,l,?_⟩
  · refine ⟨u*γ/2,half_pos (mul_pos v p),?_⟩
    intro f hf t ht
    have y := (abs_le.mp ((j f hf t ht).trans (min_le_right ..))).2
    linarith only [y,mul_le_mul_of_nonneg_left (g f hf t ht) v.le]
  linarith only [k.2]

/-- The two-sided contraction is fixed once for the entire chain. -/
structure Sequence (D W : Set Space) (K : Finset Reading) (α β : ℝ) (U : ℕ → Set Space) : Prop where
  start : U 0 = D
  anchor : ∀ n, Anchor W K (U n)
  order : Antitone U
  lower : ∀ n, α*volume.real (U n) ≤ volume.real (U (n+1))
  upper : ∀ n, volume.real (U (n+1)) ≤ β*volume.real (U n)

theorem iterate (h : Anchor W K D) (b : ∀ f ∈ K, Blended W f)
    (a : α ∈ Ioo (0:ℝ) 1) (c : β ∈ Ioo α 1) :
    ∃ U, Sequence D W K α β U := by
  let A := {Z : Set Space // Anchor W K Z}
  have v (X : A) : ∃ Y : A, Y.val ⊆ X.val ∧
      α*volume.real X.val ≤ volume.real Y.val ∧ volume.real Y.val ≤ β*volume.real X.val := by
    obtain ⟨Z,g,s,k,l⟩ := advance X.2 b a c
    exact ⟨⟨Z,g⟩,s,k,l⟩
  choose next m using v
  let R (n : ℕ) : A := next^[n] ⟨D,h⟩
  have e (n) : R (n+1) = next (R n) := Function.iterate_succ_apply' ..
  exact ⟨fun n => (R n).val,rfl,fun n => (R n).2,antitone_nat_of_succ_le
    (fun n => by simpa only [e] using (m (R n)).1),
    fun n => by simpa only [e] using (m (R n)).2.1,
    fun n => by simpa only [e] using (m (R n)).2.2⟩

end Balancing

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
