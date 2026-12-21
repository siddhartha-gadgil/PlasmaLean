/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWireField
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Simultaneous positive clearance for finitely many disjoint wires -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set Filter Topology Fields Metric

private theorem clear_of_closed {A B : Set Space} (a : IsCompact A) (b : IsClosed B)
    (h : Disjoint A B) : ∀ᶠ r : ℝ in 𝓝[>] 0, Disjoint (cthickening r A) B := by
  obtain ⟨d,p,s⟩ := a.exists_cthickening_subset_open b.isOpen_compl
    (disjoint_left.mp h)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with r hr
  exact disjoint_left.mpr (fun _ hx => s (cthickening_mono hr.le A hx))

theorem wire_clearance {N : ℕ} {K : Set Space} [CompactSpace ↥K]
    {γ : Fin N → ℝ → Space} (ok : ∀ i, LoopOK K (γ i))
    (sep : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j)))) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, (∀ i, Disjoint (cthickening r (range (γ i))) K) ∧
      Pairwise (fun i j => Disjoint (cthickening r (range (γ i)))
        (cthickening r (range (γ j)))) := by
  apply Eventually.and
  · apply eventually_all.mpr
    intro i
    apply clear_of_closed (ok i).compact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
    exact disjoint_left.mpr (by rintro x ⟨t,rfl⟩; exact (ok i).2.2.2.1 t)
  · unfold Pairwise
    simp only [eventually_all]
    intro i j h
    obtain ⟨d,p,s⟩ := (ok i).compact.exists_cthickening_subset_open
      (ok j).compact.isClosed.isOpen_compl (disjoint_left.mp (sep h))
    have c := clear_of_closed (ok j).compact (isClosed_cthickening (E := range (γ i)) (δ := d))
      (disjoint_left.mpr (fun _ hx hy => s hy hx))
    filter_upwards [c,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p)] with r e hr
    exact e.symm.mono_left (cthickening_mono hr.le _)

end PlasmaLean.Circular.CoilControl
