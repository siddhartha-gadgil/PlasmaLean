/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageSide

/-! # Comparing the two side labels on a single history -/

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

def label (h : Space → ℝ) (z : Book) : ℝ := if z ∈ side h then 1 else 0

def gap (χ h : Space → ℝ) (z : Book) (s : Phase) := χ s.2.1 - label h z

theorem gap_le (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) (h : Space → ℝ)
    (z : Book) (s : Phase) : |gap χ h z s| ≤ 1 := by
  obtain ⟨p,b⟩ := q s.2.1
  unfold gap label
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem delta_eq (p : Process D y i P) (a : u ∈ tests y i) :
    ∀ᵐ z ∂P, delta u z = u.1 (z last) - along u.2.1 0 10 z - u.1 (z first) := by
  filter_upwards [(p.equation u a).2,p.histories] with z f g
  have e := g.2.1 first
  have l := g.2.1 last
  rw [instant_first] at e
  rw [instant_last] at l
  simp [delta,f.1,start,stop,compensatedAt,e,l,along]

theorem charge_eq (d : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i)
    (h : Space → ℝ) (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂P, charge y i χ h u z =
      gap χ h z (z last) * u.1 (z last) - gap χ h z (z first) * u.1 (z first) -
      along (fun s => gap χ h z s * u.2.1 s) 0 10 z := by
  obtain ⟨_,f,g⟩ := regularity d a
  obtain ⟨l,b⟩ := flow_int d a c q
  obtain ⟨_,n,j⟩ := regularity d (gate_mem a c)
  filter_upwards [delta_eq p a,delta_eq p (gate_mem a c),(p.integrable _ f g).1,
    (p.integrable _ l b).1,(p.integrable _ n j).1] with z e w x r t
  have v : along (fun s => gap χ h z s * u.2.1 s) 0 10 z =
      along (gate y i χ u).2.1 0 10 z - along (flow i χ u) 0 10 z -
        label h z * along u.2.1 0 10 z := by
    unfold along
    rw [← integral_sub (t.mono_set inter_subset_right) (r.mono_set inter_subset_right),
      ← integral_const_mul,← integral_sub ((t.mono_set inter_subset_right).sub' (r.mono_set inter_subset_right))
        ((x.mono_set inter_subset_right).const_mul _)]
    apply integral_congr_ae
    filter_upwards with s
    simp only [gate_drift,gap]
    ring
  have t : (side h).indicator (delta u) z = label h z * delta u z := by
    by_cases k : z ∈ side h <;> simp [label,k]
  rw [charge,t,e,w,v]
  simp only [gate,Jet.product,scalar,gap]
  ring

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
