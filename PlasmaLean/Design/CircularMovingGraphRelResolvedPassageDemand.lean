/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageBound

/-! # A passage flux requires a positive mass of visitors -/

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

theorem point_zero (d : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i)
    (h : Space → ℝ) (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    ∀ᵐ z ∂P, Throughout z (EqualAt χ h u z) → charge y i χ h u z = 0 := by
  filter_upwards [charge_eq d p a h c q] with z e k
  have l : along (fun s => gap χ h z s * u.2.1 s) 0 10 z = 0 := by
    unfold along
    refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.inter
      (show MeasurableSet (lived z) from measurableSet_Ioc))] with t ht
    rcases k.2.2 t ht.2 with r | r
    · exact mul_eq_zero.mpr (Or.inl r)
    exact mul_eq_zero.mpr (Or.inr r.2)
  have v (s : Phase) (w : EqualAt χ h u z s) : gap χ h z s * u.1 s = 0 :=
    mul_eq_zero.mpr (w.imp_right And.left)
  rw [e,l,v _ k.2.1,v _ k.1,sub_zero,sub_zero]

/-- Compare a fixed side label, assigned at entry, with smooth side
indicators. Each history contributes at most twelve times the test bound,
regardless of how often it meets the marked surface. -/
theorem demand (d : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i)
    {E : Set Book} {χ : ℕ → Space → ℝ} {A : ℝ}
    (l : Continuous h) (j : 0 ≤ C) (b : ∀ᵐ z ∂P, Throughout z (BoundedAt u C))
    (c : ∀ n, ContDiff ℝ ∞ (χ n)) (q : ∀ n x, χ n x ∈ Icc (0:ℝ) 1)
    (f : ∀ᵐ z ∂P, z ∉ E → ∀ᶠ n in atTop, Throughout z (EqualAt (χ n) h u z))
    (t : ∀ᶠ n in atTop, A ≤ ∫ s, flow i (χ n) u s ∂occupied D y i 0 10) :
    A ≤ 12*C * P.real E := by
  have := p.finite
  have w (n : ℕ) := charge_mean d p a l (c n) (q n)
  refine supported_limit (fun n => (w n).1)
    (fun n => point_bound d p a h (c n) (q n) j b) ?_ ?_
  · filter_upwards [f,ae_all_iff.mpr (fun n => point_zero d p a h (c n) (q n))] with z r v h
    exact (r h).mono fun n h => v n h
  filter_upwards [t] with n s
  exact s.trans_eq (w n).2.symm

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
