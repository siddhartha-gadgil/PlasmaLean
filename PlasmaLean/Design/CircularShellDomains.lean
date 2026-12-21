/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellAmbient

/-! # A collar containing the entire closed shell -/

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

open PhaseData Stress

theorem shell_domains {R z R₀ z₀ : ℝ → ℝ → ℝ} {V : Set Space} {a ε : ℝ} {B : Space → Space}
    (dom : range (torusMap R z) ⊆ domain) (i : EmbeddedTorus R z) (ref : EmbeddedTorus R₀ z₀)
    (eq : range (torusMap R₀ z₀) = range (torusMap R z))
    (c : ConfiningCore B R z a ε) (op : IsOpen V) (sub : range (torusMap R z) ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {S w : ℝ → ℝ → ℝ}, EmbeddedTorus S w →
      Disjoint (range (torusMap S w)) (closure (core R z)) →
      C1Move (torusMap R₀ z₀) (torusMap S w) δ →
      closure (core R z) ⊆ core S w ∧
      ∀ W : Set Space, range (torusMap S w) ⊆ W → StackDomains R z S w domain V W := by
  let U := V \ {circle 0}
  have mem : range (torusMap R₀ z₀) ⊆ U := by
    rw [eq]
    intro x hx
    refine ⟨sub hx,?_⟩
    rintro (rfl : x = circle 0)
    obtain ⟨y,hy⟩ := c.connected.nonempty
    exact (show JoinedIn (range (torusMap R z))ᶜ (circle 0) y from hy).source_mem hx
  obtain ⟨δ,pd,move⟩ := ambient_move ref (op.sdiff isClosed_singleton) mem
  refine ⟨δ,pd,?_⟩
  intro S w o dis close
  obtain ⟨e,map,off⟩ := move o close
  rw [eq] at map
  have fix := off (circle 0) (by simp)
  have cl := i.periodicTorus.isCompact_range_torusMap.isClosed
  have nested := nest_core i o c.connected.nonempty dis
  have middle := shell_subset e fix map (V := V) (fun x hx => off x (fun h => hx h.1)) sub cl
  have oi := o.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn (circle 0)
  have into : range (torusMap S w) ⊆ V := by
    rw [← map]
    rintro _ ⟨x,hx,rfl⟩
    by_contra hn
    have ee : e x = x := e.injective (off _ (fun h => hn h.1))
    exact hn (ee.symm ▸ (sub hx : x ∈ V))
  refine ⟨nested,fun W hw => ⟨i,o,c.op,oi,c.compact,shell_compact e fix map c.compact,
    subset_closure.trans nested,c.regular,middle,?_,subset_inter into hw⟩⟩
  exact subset_inter dom sub

end Persist

end PlasmaLean.Circular.Construction.Flow
