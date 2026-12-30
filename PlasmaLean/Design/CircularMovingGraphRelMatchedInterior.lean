/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInput

/-! # Supremum error and exact off-layer agreement for both bulk phases -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {r R L a b M : ℝ}

variable {u : Input} {x : Space}

def Bulk (u : Input) (r a b : ℝ) (x : Space) (d : ℝ) :=
  (ball x r ⊆ u.I ∧ a = 32*d) ∨ (ball x r ⊆ u.O \ u.I ∧ b = 32*d)

theorem Bulk.pressure (h : Valid r R L a b M u) (p : 0 < r) {d : ℝ}
    (e : Bulk u r a b x d) :
    fraction r u.O x = 1 ∧ u.pressure r a b x = 32*d := by
  rcases e with ⟨i,s⟩|⟨i,s⟩
  · rw [← s]
    exact trial_core p h.inside i
  rw [← s]
  exact trial_shell p h.measurable i

theorem Bulk.current (h : Valid r R L a b M u) (p : 0 < r)
    (j : ∀ᵐ y ∂u.μ, y ∈ frontier u.I ∪ frontier u.O)
    {d : ℝ} (e : Bulk u r a b x d) :
    sheetCurrent r u.μ u.V x = 0 := by
  apply no_current p j
  intro t
  obtain ⟨y,i,l⟩ := mem_thickening_iff.mp t
  have m : y ∈ ball x r := by rwa [mem_ball,dist_comm]
  have c : ball x r ⊆ u.O := e.elim
    (fun g => g.1.trans h.inside) (fun g => g.1.trans sdiff_subset)
  rcases i with i|i
  · rcases e with ⟨g,_⟩|⟨g,_⟩
    · exact i.2 (interior_maximal g isOpen_ball m)
    exact (closure_compl (s:=u.Iᶜ) ▸ (show y ∈ closure u.Iᶜᶜ by simpa using i.1) :
      y ∈ (interior u.Iᶜ)ᶜ) (interior_maximal (fun _ hy => (g hy).2) isOpen_ball m)
  exact i.2 (interior_maximal c isOpen_ball m)

open Flight.Species Kernel

variable {z₀ : Preparation} {c N : ℝ} {z : Zone z₀ c N}
  {q D : ℝ}

theorem bulk_agreement (h : Valid r R L a b M u) (p : 0 < r)
    (j : ∀ᵐ y ∂u.μ, y ∈ frontier u.I ∪ frontier u.O)
    (t : Agreement z q r L D (u.sources r a b)) {d : ℝ} (e : Bulk u r a b x d) :
    (∀ y, |launch z q (u.sources r a b).data (x,y) - distribution z d y| ≤ D * (r/L)) ∧
    (u.S x = 0 → ∀ y, launch z q (u.sources r a b).data (x,y) = distribution z d y) := by
  obtain ⟨g,b⟩ := e.pressure h p
  have i := e.current h p j
  have l : 1/2 ≤ fraction r u.O x := by rw [g]; norm_num
  exact ⟨t.sup x l i d b,fun a => t.outside x l i a d b⟩

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
