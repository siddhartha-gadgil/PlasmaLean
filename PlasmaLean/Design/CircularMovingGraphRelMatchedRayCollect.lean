/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayTransport

/-! # Gluing the estimates on a compact interface -/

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

open PhaseData Dilute.FirstFlux Forms CoilControl CoilControl.SmoothBoundary CurvedFace Mollifier Mollifier.Residual

variable {O K W U V : Set Space} {b : Surface O} {r M : ℝ}
  {f : Space → Space} {ψ φ χ : Space → ℝ}


theorem LocalTransfer.union (a : Anchor φ) (o : IsOpen U) (p : IsOpen V)
    (l : LocalTransfer b W φ U) (t : LocalTransfer b W φ V) :
    LocalTransfer b W φ (U ∪ V) := by
  intro K c s M m
  obtain ⟨χ,d,z,h,j⟩ := split_cutoff c o p s
  let ρ := fun x => 1 - χ x
  have q : Set.range ρ ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨x,rfl⟩
    have v := z (mem_range_self x)
    exact ⟨sub_nonneg.mpr v.2,sub_le_self _ v.1⟩
  obtain ⟨A,pa,ha⟩ := local_cut b c d z m
  obtain ⟨B,pb,hb⟩ := local_cut b c (contDiff_const.sub d) q m
  obtain ⟨ε,C,i,k,e⟩ := l (K ∩ tsupport χ) (c.inter_right (isClosed_tsupport _))
    (inter_subset_right.trans h) A pa
  obtain ⟨δ,D,u,w,y⟩ := t (K ∩ tsupport ρ) (c.inter_right (isClosed_tsupport _)) j B pb
  refine ⟨min 1 (min ε δ),C+D,by positivity,add_nonneg k w,?_⟩
  intro r hr f g v
  obtain ⟨r₁,r₂⟩ := le_min_iff.mp hr.2
  obtain ⟨rε,rδ⟩ := le_min_iff.mp r₂
  have hf := ha r ⟨hr.1,r₁⟩ f g v
  have hg := hb r ⟨hr.1,r₁⟩ f g v
  have left := e r ⟨hr.1,rε⟩ _ hf
    (subset_inter ((tsupport_smul_subset_right _ _).trans v) (tsupport_smul_subset_left _ _))
  have right := y r ⟨hr.1,rδ⟩ _ hg
    (subset_inter ((tsupport_smul_subset_right _ _).trans v) (tsupport_smul_subset_left _ _))
  have eq : (fun x => χ x • f x + ρ x • f x) = f := by
    funext x
    rw [← add_smul,show χ x + ρ x = 1 by unfold ρ; ring,one_smul]
  have E := left.add right
  have id (x : Space) : χ x • f x - deposit φ (fun y => χ y • f y) x +
      (ρ x • f x - deposit φ (fun y => ρ y • f y) x) = f x - deposit φ f x := by
    have re := deposit_add a (load hf) (load hg) x
    rw [eq] at re
    rw [re]
    calc
      _ = χ x • f x + ρ x • f x - (deposit φ (fun y => χ y • f y) x +
          deposit φ (fun y => ρ y • f y) x) := by abel
      _ = _ := congrArg (fun v => v - _) (congrFun eq x)
  unfold ρ at id
  simpa only [id] using E

theorem LocalTransfer.empty (b : Surface O) (W : Set Space) (φ : Space → ℝ) :
    LocalTransfer b W φ ∅ := by
  intro K _ s M _
  refine ⟨1,0,one_pos,le_rfl,?_⟩
  intro r _ f _ g
  have u (x : Space) : f x = 0 := image_eq_zero_of_notMem_tsupport (fun m => s (g m))
  have w (z : Space) : f z - deposit φ f z = 0 := by simp [deposit,move,u]
  simp_rw [w]
  exact Relative.zero _ _ _

theorem Collar.collect (g : Collar b W U) (a : Anchor φ) (s : tsupport φ ⊆ U)
    (m : 0 < M) : ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ r ∈ Ioc (0:ℝ) ε,
      ∀ f : Space → Space, Estimates b r M f →
        Relative W (fraction r O) r C (fun y => f y - deposit φ f y) := by
  have c := compact_layer b
  obtain ⟨V,o,v,t⟩ := open_induction c (LocalTransfer b W φ)
    ⟨∅,isOpen_empty,LocalTransfer.empty b W φ⟩
    (fun _ _ => LocalTransfer.union a) (fun _ => g.local_transfer a s)
  obtain ⟨δ,p,q⟩ := c.exists_cthickening_subset_open o v
  obtain ⟨ε,C,h,l,z⟩ := t _ (closed_layer b δ) q M m
  refine ⟨min δ ε,C,lt_min p h,l,?_⟩
  intro r hr f d
  exact z r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩ f d
    ((Inward.supported d).trans (cthickening_mono (hr.2.trans (min_le_left _ _)) _))

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
