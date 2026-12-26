/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingConeSides

/-! # Uniform collar bounds from Cartesian weak derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth



open AmbientShift.Cone
variable {U V : Set Space} {x : Space}


variable {K S : Set Space} {n : ℕ} {f : Space → ℝ}

private theorem weak_two (hn : 2 ≤ n) (h : WindowH V n f) : WindowH V 2 f := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih h.1

/-- The same open window works simultaneously along a compact part
of the interface. The bound need only hold on the original side. -/
theorem scalar_collar_bound (mu : MeasurableSet U) (cp : IsCompact K)
    (cs : IsCompact S) (inside : S ⊆ interior K)
    (side : ∀ x ∈ S, Side U x) (hn : 2 ≤ n) (h : WindowH (U ∩ K) n f) :
    ∃ O : Set Space, IsOpen O ∧ S ⊆ O ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ y ∂volume.restrict U, y ∈ O → ‖f y‖ ≤ C := by
  apply cs.induction_on (p := fun T => ∃ O : Set Space, IsOpen O ∧ T ⊆ O ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᵐ y ∂volume.restrict U, y ∈ O → ‖f y‖ ≤ C)
  · exact ⟨∅,isOpen_empty,Subset.rfl,0,le_rfl,by simp⟩
  · rintro A B i ⟨O,o,s,b⟩
    exact ⟨O,o,i.trans s,b⟩
  · rintro A B ⟨O,o,s,C,c,b⟩ ⟨P,p,r,D,d,e⟩
    refine ⟨O ∪ P,o.union p,union_subset_union s r,C+D,add_nonneg c d,?_⟩
    filter_upwards [b,e] with y u v hy
    exact hy.elim (fun t => (u t).trans (le_add_of_nonneg_right d))
      (fun t => (v t).trans (le_add_of_nonneg_left c))
  intro x hx
  have sk : Side (U ∩ K) x := by
    obtain ⟨d,cd,w,e⟩ := side x hx
    refine ⟨d,cd,w,?_⟩
    filter_upwards [e,mem_interior_iff_mem_nhds.mp (inside hx)] with y hy my
    exact ⟨fun h => hy.1 h.1,fun h => ⟨hy.2 h,my⟩⟩
  obtain ⟨T,t,C,c,b⟩ := sk.local_bound cp inter_subset_right (mu.inter cp.measurableSet)
    (weak_two hn h)
  let O := interior T ∩ interior K
  have op : IsOpen O := isOpen_interior.inter isOpen_interior
  refine ⟨O,mem_nhdsWithin_of_mem_nhds (op.mem_nhds
    ⟨mem_interior_iff_mem_nhds.mpr t,inside hx⟩),O,op,Subset.rfl,C,c,?_⟩
  rw [inter_comm,← Measure.restrict_restrict cp.measurableSet] at b
  filter_upwards [(ae_restrict_iff' cp.measurableSet).mp b]
    with y hy m using hy (interior_subset m.2) (interior_subset m.1)

/-- Cartesian derivative control through order two suffices for the
local essential supremum bound required by the mixed product. -/
theorem vector_collar_bound (mu : MeasurableSet U) (cp : IsCompact K)
    (cs : IsCompact S) (inside : S ⊆ interior K)
    (side : ∀ x ∈ S, Side U x) (hn : 2 ≤ n)
    {v : gradientSpace U} (h : VectorH (U ∩ K) n v) :
    ∃ O : Set Space, IsOpen O ∧ S ⊆ O ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ y ∂volume.restrict U, y ∈ O → ‖v.val y‖ ≤ C := by
  choose O op sub r using fun i => scalar_collar_bound mu cp cs inside side hn
    (h (unitAxis i))
  choose C p b using r
  refine ⟨⋂ i, O i,isOpen_iInter_of_finite op,subset_iInter sub,
    ∑ i, C i,Finset.sum_nonneg (fun i _ => p i),?_⟩
  filter_upwards [ae_all_iff.mpr b] with y hy m
  have eq : v.val y = ∑ i : Fin 3, ⟪unitAxis i,v.val y⟫ • unitAxis i := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three,unitAxis]
  conv_lhs => rw [eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_smul,show ‖unitAxis i‖ = 1 by simp [unitAxis],mul_one]
  exact hy i (mem_iInter.mp m i)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
