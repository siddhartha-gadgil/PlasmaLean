/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageBridge
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageLimit

/-! # Upper bound on a first-contact detector -/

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

def EqualAt (χ h : Space → ℝ) (u : Jet Phase) (z : Book) (s : Phase) :=
  gap χ h z s = 0 ∨ (u.1 s = 0 ∧ u.2.1 s = 0)

def BoundedAt (u : Jet Phase) (C : ℝ) (s : Phase) :=
  |u.1 s| ≤ C ∧ |u.2.1 s| ≤ C

def Throughout (z : Book) (r : Phase → Prop) :=
  r (z first) ∧ r (z last) ∧ ∀ t ∈ lived z, r (travel z t)

theorem point_bound (d : Cuts.Regular D) (p : Process D y i P) (a : u ∈ tests y i)
    (h : Space → ℝ) (c : ContDiff ℝ ∞ χ) (q : ∀ x, χ x ∈ Icc (0:ℝ) 1) (j : 0 ≤ C)
    (b : ∀ᵐ z ∂P, Throughout z (BoundedAt u C)) :
    ∀ᵐ z ∂P, ‖charge y i χ h u z‖ ≤ 12*C := by
  filter_upwards [b,charge_eq d p a h c q] with z k e
  rw [e,Real.norm_eq_abs]
  have f (s : Phase) (x : ℝ) (r : |x| ≤ C) : |gap χ h z s * x| ≤ C := by
    rw [abs_mul]
    exact (mul_le_mul (gap_le q h z s) r (abs_nonneg _) one_pos.le).trans_eq (one_mul _)
  have l : |along (fun s => gap χ h z s * u.2.1 s) 0 10 z| ≤ C * 10 := by
    rw [← Real.norm_eq_abs,along]
    have w : volume (Ioc (0:ℝ) 10 ∩ lived z) < ⊤ :=
      (measure_mono inter_subset_left).trans_lt measure_Ioc_lt_top
    refine (norm_setIntegral_le_of_norm_le_const w (fun t ht =>
      (Real.norm_eq_abs _).trans_le (f _ _ (k.2.2 t ht.2).2))).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ j
    exact (measureReal_mono inter_subset_left measure_Ioc_lt_top.ne).trans_eq (by simp)
  exact (abs_sub _ _).trans ((add_le_add (abs_sub _ _) l).trans
    ((add_le_add_left (add_le_add (f _ _ k.2.1.1) (f _ _ k.1.1)) _).trans_eq (by ring)))

end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
