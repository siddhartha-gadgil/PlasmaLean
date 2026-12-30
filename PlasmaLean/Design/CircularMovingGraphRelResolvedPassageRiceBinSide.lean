/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceBinHeld

/-! # Predictable side label at the start of a window -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal

variable {ℓ M : ℝ} {ψ : ℕ → ℝ → ℝ} {κ : ℕ → ℝ} {A : Set Space}

variable {s Δ : ℝ} {a b : I}
namespace Bin

def side (a : I) (h : Space → ℝ) := {z : Book | 0 < h (travel z a).2.1}

def label (a : I) (h : Space → ℝ) (z : Book) := if z ∈ side a h then (1:ℝ) else 0

def gap (a : I) (χ h : Space → ℝ) (z : Book) (s : Phase) := χ s.2.1 - label a h z

theorem gap_le (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) (a : I) (h : Space → ℝ)
    (z : Book) (s : Phase) : |gap a χ h z s| ≤ 1 := by
  obtain ⟨p,b⟩ := q s.2.1
  unfold gap label
  split <;> rw [abs_le] <;> constructor <;> linarith

def delta (a b : I) (u : Jet Phase) (z : Book) :=
  realCorrected u b z - realCorrected u a z

theorem delta_int (p : Process D y i P) (j : u ∈ tests y i) :
    Integrable (delta a b u) P :=
  ((p.equation u j).1.integrable b).sub ((p.equation u j).1.integrable a)

theorem delta_mean (p : Process D y i P) (j : u ∈ tests y i) (ab : a ≤ b)
    {A : Set Book} (m : MeasurableSet[available a] A) :
    (∫ z in A, delta a b u z ∂P) = 0 := by
  have := p.finite
  have h := (p.equation u j).1
  unfold delta
  rw [integral_sub (h.integrable b).integrableOn
    (h.integrable a).integrableOn,h.setIntegral_eq ab m,sub_self]

theorem delta_eq (d : Cuts.Regular D) (p : Process D y i P) (j : u ∈ tests y i) (ab : a ≤ b) :
    ∀ᵐ z ∂P, delta a b u z = u.1 (travel z b) - along u.2.1 a b z - u.1 (travel z a) := by
  obtain ⟨_,f,g⟩ := regularity d j
  filter_upwards [(p.equation u j).2,(p.integrable _ f g).1] with z h k
  rw [delta,h.1,h.1,compensatedAt,compensatedAt,along_add k a.property.1 (show (a:ℝ) ≤ b from ab)]
  ring

end Bin
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
