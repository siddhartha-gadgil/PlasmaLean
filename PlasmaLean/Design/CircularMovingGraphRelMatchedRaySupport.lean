/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayTensor

/-! # A symmetric stress supported on segments from the anchor -/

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


/-- The region reached from an initial set K by joining to a loaded
point in L. It includes K also when L is empty. -/
def region (K L : Set Space) :=
  K ∪ (fun p : (Space × Space) × ℝ => (1-p.2) • p.1.1 + p.2 • p.1.2) ''
    ((K ×ˢ L) ×ˢ Icc 0 1)

theorem compact_region {K L : Set Space} (c : IsCompact K) (d : IsCompact L) :
    IsCompact (region K L) :=
  c.union (((c.prod d).prod isCompact_Icc).image (by fun_prop))

theorem along_region {K L : Set Space} {z b y : Space} {s : ℝ}
    (hb : b ∈ K) (hy : y ∈ L) (hs : s ∈ Icc (0:ℝ) 1)
    (e : (1-s) • b + s • y = z) : z ∈ region K L :=
  Or.inr ⟨((b,y),s),⟨⟨hb,hy⟩,hs⟩,e⟩

variable {ψ : Space → ℝ} {f : Space → Space} {z : Space}

theorem vanish_tensor (v b y : Space)
    (off : ¬ (b ∈ tsupport ψ ∧ y ∈ tsupport f)) :
    tensor ψ f v b y = 0 := by
  by_cases hb : b ∈ tsupport ψ
  · have hy : y ∉ tsupport f := fun hy => off ⟨hb,hy⟩
    simp [tensor,row,pair,image_eq_zero_of_notMem_tsupport hy]
  · simp [tensor,row,pair,weight,image_eq_zero_of_notMem_tsupport hb,
      fderiv_of_notMem_tsupport ℝ hb]

theorem vanish_mix (v : Space) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (off : z ∉ region (tsupport ψ) (tsupport f)) :
    mix (tensor ψ f v) (s,z) = 0 := by
  rcases hs.2.eq_or_lt with rfl|lt
  · rw [from_end]
    have h (b : Space) : tensor ψ f v b z = 0 :=
      vanish_tensor _ _ _ fun a => off (along_region a.1 a.2 hs (by simp))
    simp [h]
  · rw [start _ lt]
    have h (y : Space) : tensor ψ f v (base (1-s) z y) y = 0 :=
      vanish_tensor _ _ _ fun a => off (along_region a.1 a.2 hs
        (by simpa only [sub_sub_cancel] using base_eq (sub_pos.mpr lt).ne' z y))
    simp [slice,h]

theorem vanish (v : Space) (off : z ∉ region (tsupport ψ) (tsupport f)) :
    correction ψ f v z = 0 := by
  have bz : z ∉ tsupport ψ := fun h => off (Or.inl h)
  rw [correction,image_eq_zero_of_notMem_tsupport bz,zero_smul,zero_add]
  unfold sweep
  exact integral_eq_zero_of_ae
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ hs => vanish_mix v hs off)

/-- An exact local solution of the symmetric divergence equation for
every smooth compactly supported force with zero force and torque. -/
theorem localized_stress (a : Anchor ψ) (h : Balanced f) :
    ∃ S : Space → Space →ₗ[ℝ] Space,
      (∀ v, ContDiff ℝ ∞ (fun x => S x v)) ∧
      (∀ x v w, ⟪S x v,w⟫ = ⟪v,S x w⟫) ∧
      (∀ x v, fieldDiv (fun z => S z v) x = -⟪f x,v⟫) ∧
      (∀ v, HasCompactSupport (fun x => S x v)) ∧
      (∀ x ∉ region (tsupport ψ) (tsupport f), S x = 0) := by
  refine ⟨stress a h,correction_smooth a h,fun x v w => correction_symmetric a h v w x,
    fun x v => correction_div a h v x,?_,?_⟩
  · exact fun v => hasCompactSupport_of_vanish
      (compact_region a.compact.isCompact h.compact.isCompact) (fun _ => vanish v)
  · exact fun _ hx => LinearMap.ext fun v => vanish v hx

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
