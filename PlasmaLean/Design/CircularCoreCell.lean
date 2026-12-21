/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoreCharts
public import PlasmaLean.Design.CircularOrientedChart
public import PlasmaLean.Design.CircularShellFunction
public import PlasmaLean.Design.CircularGlueBoundary
public import PlasmaLean.Design.CircularNestedCores

/-! # Regular equations for the core and shell of two nested magnetic tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData

open Set Filter Topology Fields Forms Contract Boundary

variable {R z V u : ℝ → ℝ → ℝ} {B : Space → Space} {a b ε ι κ : ℝ}

theorem core_cell (data : ConfiningCore B R z a ε) (emb : EmbeddedTorus R z)
    (ft : FieldTorus B R z ι) :
    ∃ r, Cell B (core R z) (range (torusMap R z)) r ∧
      closure (core R z) = core R z ∪ range (torusMap R z) ∧
      range (torusMap R z) ⊆ closure (closure (core R z))ᶜ := by
  obtain ⟨conn,op,ne,cp,off,fr,flat⟩ := core_charts data emb
  obtain ⟨one,two⟩ := Lorentz.both_sides conn op ne (by
    by_contra! empty
    exact cp.ne_univ (by simpa using congrArg (fun s : Set Space => sᶜ) empty))
    off fr (fun x hx => by
      obtain ⟨e,m,h,_⟩ := flat x hx
      exact ⟨e,m,h⟩)
  have eq : closure (core R z) = core R z ∪ range (torusMap R z) := by
    refine Subset.antisymm (fun x h => or_iff_not_imp_left.mpr fun n => fr ?_)
      (union_subset subset_closure one)
    rw [op.frontier_eq]
    exact ⟨h,n⟩
  obtain ⟨r,smooth,pos,nonneg,reg⟩ := Boundary.glue op cp (fun x h => by
    obtain ⟨e,m,j,c,d⟩ := flat x (fr h)
    exact oriented_patch op off fr one two (fr h) e m j c d)
  have zero (x) : r x = 0 ↔ x ∈ range (torusMap R z) := by
    refine ⟨fun h => fr ?_,fun h => le_antisymm (le_of_not_gt fun p => off x
      ((pos x).mp p) h) ((nonneg x).mpr (one h))⟩
    rw [op.frontier_eq]
    exact ⟨(nonneg x).mp h.ge,fun m => h.not_gt ((pos x).mpr m)⟩
  exact ⟨r,⟨smooth,pos,zero,fun x h => reg x ((zero x).mpr h),
    torus_tangent emb ft (fun x h => (zero x).mpr h)
      (fun x _ => smooth.differentiable (by norm_num) x)⟩,eq,two⟩

def shell (R z V u : ℝ → ℝ → ℝ) := core V u \ closure (core R z)

theorem nested_cells (n : NestedCores B R z V u a b ε)
    (i : EmbeddedTorus R z) (o : EmbeddedTorus V u)
    (fi : FieldTorus B R z ι) (fo : FieldTorus B V u κ) :
    ∃ r s, Cell B (core R z) (range (torusMap R z)) r ∧
      Cell B (shell R z V u) (range (torusMap R z) ∪ range (torusMap V u)) s ∧
      (shell R z V u).Nonempty ∧
      closure (core V u) = core V u ∪ range (torusMap V u) := by
  obtain ⟨r,hi,eq,two⟩ := core_cell n.inner i fi
  obtain ⟨s,ho,eq',_⟩ := core_cell n.outer o fo
  have inc := n.closure_inside
  rw [eq] at inc
  refine ⟨r,fun x => -r x * s x,hi,?_,?_,eq'⟩
  · unfold shell
    rw [eq]
    exact hi.shell ho inc
  · have x := mem_range_self (f := torusMap R z) 0
    exact mem_closure_iff.mp (two x) _ n.outer.op (n.surface_inside x)

end PlasmaLean.Circular.Construction.Flow.PhaseData
