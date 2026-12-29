/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPulsePair
public import PlasmaLean.Design.CircularMovingGraphWallFamily

/-! # The exact boundary of each confining cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- The two-sided collar identifies the full boundary of a bounded nonempty component. -/
theorem boundary (h : EmbeddedTorus R z) (cp : IsCompact (closure (core R z)))
    (ne : (core R z).Nonempty) : frontier (core R z) = range (torusMap R z) := by
  have cl := h.periodicTorus.isCompact_range_torusMap.isClosed
  have conn := isPreconnected_range h.periodicTorus.continuous_torusMap
  have op : IsOpen (core R z) := cl.isOpen_compl.pathComponentIn _
  have off : ∀ x ∈ core R z, x ∉ range (torusMap R z) :=
    fun _ hx => pathComponentIn_subset hx
  have fr : frontier (core R z) ⊆ range (torusMap R z) := component_frontier cl _
  obtain ⟨one,_⟩ := Lorentz.both_sides conn op ne (by
    by_contra! empty
    exact cp.ne_univ (by simpa using congrArg (fun s : Set Space => sᶜ) empty))
    off fr (fun x hx => by
      obtain ⟨e,m,h,_⟩ := h.flatten hx
      exact ⟨e,m,h⟩)
  apply Subset.antisymm fr
  rw [op.frontier_eq]
  exact fun _ hx => ⟨one hx,fun hn => off _ hn hx⟩

/-- Joint statement for any realized torus with its actual confining cell. -/
theorem realized_boundary {p : Poly} {s : InteriorSeed p} {B : Space → Space} {b : ℝ}
    (t : s.RealizedTorus B R z) (c : ConfiningCore B R z a b) :
    frontier (core R z) = range (torusMap R z) :=
  boundary t.emb c.compact c.connected.nonempty

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space} {v : TraceVacuum l j A M G F}

/-- Both corrected interfaces, with their fixed pointwise labels. -/
theorem corrected_boundary (u : WallData v H μ p q b i o U J D W Ψ C) :
    frontier (core v.R v.z) = range (torusMap v.R v.z) ∧
    frontier (core v.S v.w) = range (torusMap v.S v.w) := by
  have fi := boundary u.ref.dom.inner u.ref.dom.ci ⟨_,u.axis⟩
  have fo := boundary u.ref.dom.outer u.ref.dom.co ⟨_,u.ref.nest (subset_closure u.axis)⟩
  rw [← u.inner, ← u.outer, ← u.first, ← u.last,
    ← Ψ.image_frontier,← Ψ.image_frontier,fi,fo]
  exact ⟨(range_comp _ _).symm,(range_comp _ _).symm⟩

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
