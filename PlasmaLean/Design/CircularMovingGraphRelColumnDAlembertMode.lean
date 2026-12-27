/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDAlembertRay

/-! # Characteristic transport of each planar Maxwell mode -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

theorem mode (k : MaxwellGroup.Kernel) (U : MaxwellGroup.State)
    {g : ℝ → MaxwellGroup.State} (c : Continuous g) {r T : ℝ}
    (h : ∀ s ∈ Icc 0 T, ∀ x ∈ closedBall (0 : Space) (r+T+1),
      k.observe (forced U g s) x = k.observe (forced U g s) (foot axis x))
    {y t : ℝ} (hy : |y| ≤ r) (ht : t ∈ Icc 0 T)
    (l : MaxwellGroup.Fiber →L[ℝ] ℝ) (σ : ℝ) (A : ℝ → ℝ) (j : ℝ × ℝ → ℝ)
    (p : |σ| ≤ 1) (cj : Continuous j)
    (eig : ∀ v, l (block axis v) = -σ * l v)
    (init : ∀ x : ℝ, |x| ≤ r+T → l (k.observe U (x • axis)) = A x)
    (drive : ∀ s ∈ Icc 0 T, ∀ x : ℝ, |x| ≤ r+T →
      l (k.observe (g s) (x • axis)) = -j (s,x)) :
    l (k.observe (forced U g t) (y • axis)) = Planar.Line.mode σ A j (t,y) := by
  let a := fun s => y - σ*(t-s)
  let f := fun s => l (k.observe (forced U g s) (a s • axis))
  have b (s : ℝ) (hs : s ∈ Icc 0 t) : |a s| ≤ r+T := by
    refine (abs_sub _ _).trans (add_le_add hy ?_)
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hs.2) p).trans
      ((sub_le_self _ hs.1).trans ht.2)
  have d (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt f (-j (s,a s)) s := by
    rw [uIcc_of_le ht.1] at hs
    have ps : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans ht.2⟩
    have da : HasDerivAt a σ s := by
      simpa [a] using (((hasDerivAt_id' s).const_sub t).const_mul σ).const_sub y
    have z := l.hasFDerivAt.comp_hasDerivAt s (ray k U c (da.smul_const axis))
    rw [axis_curl k _ (h s ps) (b s hs),map_add,map_add,drive s ps _ (b s hs),
      eig,map_smul,map_smul,smul_eq_mul,neg_mul,add_assoc,neg_add_cancel,add_zero] at z
    exact z
  have w : Continuous (fun s => -j (s,a s)) := by unfold a; fun_prop
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt d (w.intervalIntegrable _ _)
  have z := init (a 0) (b 0 ⟨le_rfl,ht.1⟩)
  rw [intervalIntegral.integral_of_le ht.1,integral_neg] at F
  simp only [f,initial,z] at F
  simp only [a,sub_zero,sub_self,mul_zero] at F
  unfold Planar.Line.mode Planar.Line.driven
  exact (eq_add_of_sub_eq' F.symm)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
