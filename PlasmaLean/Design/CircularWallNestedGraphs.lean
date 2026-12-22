/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphCore

/-! # Two graph cores remain nested inside the fixed wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
namespace CurvedFace

theorem nested_graphs {i o : CurvedFace} {R z S w : ℝ → ℝ → ℝ}
    (ri : range i.toTestFace.map = range (torusMap R z))
    (ro : range o.toTestFace.map = range (torusMap S w))
    (axis : circle 0 ∈ core R z)
    (nested : core R z ⊆ core S w)
    (inner : range i.toTestFace.map ⊆ core S w)
    {W : Set Space} (fw : core S w ⊆ W) (outer : range o.toTestFace.map ⊆ interior W) :
    ∃ d : ℝ, 0 < d ∧ ∀ v w' : Label, Continuous v → Continuous w' →
      i.Descends v → o.Descends w' → (∀ q, |v q| < d) → (∀ q, |w' q| < d) →
      i.graphCore v ⊆ o.graphCore w' ∧ o.graphCore w' ⊆ W ∧
      ∃ Φ : Space ≃ₜ Space,
        Φ '' range (torusMap R z) = range (fun q => i.tube (v q,q)) ∧
        Φ '' range (torusMap S w) = range (fun q => o.tube (w' q,q)) ∧
        Φ '' core R z = i.graphCore v ∧ Φ '' core S w = o.graphCore w' ∧
        (∀ x ∉ interior W, Φ x = x) ∧ ∀ ε : ℝ, 0 < ε → (∀ q, |v q| < ε) →
        (∀ q, |w' q| < ε) → ∀ x, dist (Φ x) x < ε := by
  have hi : circle 0 ∉ range i.toTestFace.map := by
    rw [ri]
    exact pathComponentIn_subset axis
  have out : core S w ⊆ (range o.toTestFace.map)ᶜ := by
    rw [ro]
    exact pathComponentIn_subset
  have op : IsOpen (core S w) :=
    (ro ▸ o.emb.periodicTorus.isCompact_range_torusMap.isClosed :
      IsClosed (range (torusMap S w))).isOpen_compl.pathComponentIn _
  let U := interior W \ {circle 0}
  have si : range i.toTestFace.map ⊆ U :=
    fun x h => ⟨interior_maximal fw op (inner h),fun e => hi ((show x = circle 0 from e) ▸ h)⟩
  have so : range o.toTestFace.map ⊆ U :=
    fun x h => ⟨outer h,fun e => out (nested axis) ((show x = circle 0 from e) ▸ h)⟩
  obtain ⟨d,pd,go⟩ := i.extend_both o (isOpen_interior.sdiff isClosed_singleton) si so
    (disjoint_left.mpr fun _ h => out (inner h))
  refine ⟨d,pd,?_⟩
  intro v w' cv cw dv dw sv sw
  obtain ⟨Φ,fi,fo,off,small⟩ := go v w' cv cw dv dw sv sw
  have fixed := off (circle 0) fun h => h.2 rfl
  obtain ⟨bi,im⟩ := graph_image ri fixed fi
  obtain ⟨bo,om⟩ := graph_image ro fixed fo
  refine ⟨?_,?_,Φ,bi,bo,im,om,fun _ h => off _ (fun m => h m.1),small⟩
  · rw [← im,← om]
    exact image_mono nested
  · rw [← om]
    rintro _ ⟨x,hx,rfl⟩
    by_contra bad
    have same := Φ.injective (off (Φ x) (fun m => bad (interior_subset m.1)))
    exact bad (same.symm ▸ fw hx)

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
