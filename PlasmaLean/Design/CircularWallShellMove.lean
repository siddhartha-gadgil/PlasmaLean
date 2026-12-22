/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBarrierEndpoints

/-! # Nesting and vacuum coverage from an ambient displacement -/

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

structure WallShell (i : ClockFace) (V : Set Space) (R z : ℝ → ℝ → ℝ) : Prop where
  nested : closure (core i.R i.z) ⊆ core R z
  compact : IsCompact (closure (core R z))
  shell : closure (core R z) \ core i.R i.z ⊆ V
  ambient : ∃ e : Space ≃ₜ Space, e (circle 0) = circle 0 ∧
    e '' range i.toTestFace.map = range (torusMap R z) ∧
    e '' core i.R i.z = core R z ∧ ∀ x ∉ V, e x = x

theorem ClockFace.shell_move (i : ClockFace) {R z : ℝ → ℝ → ℝ}
    (ref : EmbeddedTorus R z) (eq : range (torusMap R z) = range i.toTestFace.map)
    (ne : (core i.R i.z).Nonempty) (cp : IsCompact (closure (core i.R i.z)))
    {V : Set Space} (op : IsOpen V) (sub : range i.toTestFace.map ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S w : ℝ → ℝ → ℝ}, EmbeddedTorus S w →
      Disjoint (range (torusMap S w)) (closure (core i.R i.z)) →
      C1Move (torusMap R z) (torusMap S w) δ → WallShell i V S w := by
  have mem : range (torusMap R z) ⊆ V \ {circle 0} := by
    rw [eq]
    intro x hx
    refine ⟨sub hx,?_⟩
    rintro (rfl : x = circle 0)
    obtain ⟨y,hy⟩ := ne
    exact (show JoinedIn (range i.toTestFace.map)ᶜ (circle 0) y from hy).source_mem hx
  obtain ⟨δ,pd,move⟩ := ambient_move ref (op.sdiff isClosed_singleton) mem
  refine ⟨δ,pd,?_⟩
  intro S w o dis close
  obtain ⟨e,map,off⟩ := move o close
  rw [eq] at map
  have fix := off (circle 0) (by simp)
  have same : ∀ x ∉ V, e x = x := fun x hx => off x (fun h => hx h.1)
  unfold TestFace.map at map
  exact ⟨nest_core i.emb o ne dis,shell_compact e fix map cp,
    shell_subset e fix map same sub i.emb.periodicTorus.isCompact_range_torusMap.isClosed,
    e,fix,map,shell_homeo e fix map,same⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
