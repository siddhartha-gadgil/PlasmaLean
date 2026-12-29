/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayConnected

/-! # Splitting a load on two open sets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {K U V : Set Space} {f : Space → Space}

theorem split_cutoff (c : IsCompact K) (o : IsOpen U) (p : IsOpen V)
    (s : K ⊆ U ∪ V) :
    ∃ χ : Space → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc (0:ℝ) 1 ∧
      tsupport χ ⊆ U ∧ K ∩ tsupport (fun x => 1 - χ x) ⊆ V := by
  have j := (c.diff p).isClosed
  have b : K \ V ⊆ U := fun _ hx => (s hx.1).resolve_right hx.2
  obtain ⟨A,g,t,u⟩ := normal_exists_closure_subset j o b
  obtain ⟨B,r,d,w⟩ := normal_exists_closure_subset j g t
  obtain ⟨χ,a,z,e,h⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) g isClosed_closure w
  refine ⟨χ,a,z,by simpa only [tsupport,e] using u,?_⟩
  intro x hx
  by_contra n
  have v : x ∈ B := d ⟨hx.1,n⟩
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx.2
  filter_upwards [r.mem_nhds v] with y hy
  exact sub_eq_zero.mpr ((h y).mp (subset_closure hy)).symm

theorem Load.mul (h : Load f) {χ : Space → ℝ} (c : ContDiff ℝ ∞ χ) :
    Load (fun y => χ y • f y) :=
  ⟨c.smul h.smooth,
   hasCompactSupport_of_vanish h.compact.isCompact
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz])⟩

theorem Load.split (h : Load f) (o : IsOpen U) (p : IsOpen V)
    (s : tsupport f ⊆ U ∪ V) :
    ∃ g k : Space → Space, Load g ∧ Load k ∧ tsupport g ⊆ U ∧ tsupport k ⊆ V ∧
      f = fun y => g y + k y := by
  obtain ⟨χ,d,_,g,b⟩ := split_cutoff h.compact.isCompact o p s
  refine ⟨_,_,h.mul d,h.mul (contDiff_const.sub d) (χ := fun y => 1-χ y),
    (tsupport_smul_subset_left _ _).trans g,?_,?_⟩
  · exact (subset_inter (tsupport_smul_subset_right _ _)
      (tsupport_smul_subset_left _ _)).trans b
  · funext y
    rw [← add_smul,show χ y + (1-χ y) = 1 by ring,one_smul]

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
