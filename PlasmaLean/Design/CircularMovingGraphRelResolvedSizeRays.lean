/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSizeSphere

/-! # Covering any bounded region by linear segments to a parametrized frontier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Forms Contract
open Conduction.PlanarResponse.Opening.Meridian (cart cart_preserving)

namespace CrossingSize
variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {ρ : ℝ}

def cone (U : Space) (X : Gross.Angle → Space) (z : Space) :=
  U + (z 2) • (X (z 0,z 1) - U)

def square := angularCell ×ˢ Icc (0:ℝ) 1

theorem cart_cone (q : Gross.Angle) (s : ℝ) :
    cone U X (cart (q,s)) = U + s • (X q - U) := rfl

theorem radial_point (k : Bornology.IsBounded A) {a : Space} (i : a ∈ A) (j : a ≠ U) :
    ∃ s : ℝ, 1 ≤ s ∧ U + s • (a - U) ∈ frontier A := by
  let f : ℝ → Space := fun s => U + s • (a - U)
  have p : 0 < ‖a - U‖ := norm_pos_iff.mpr (sub_ne_zero.mpr j)
  obtain ⟨M,m⟩ := k.closure.subset_closedBall U
  have e : f 1 = a := by simp [f]
  have u := m (subset_closure i)
  rw [mem_closedBall,dist_eq_norm] at u
  have g : 1 ≤ (M+1) / ‖a - U‖ := (le_div_iff₀ p).mpr (by linarith only [u])
  have o : f ((M+1) / ‖a - U‖) ∉ closure A := by
    intro y
    have l := m y
    unfold f at l
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans g),div_mul_cancel₀ _ p.ne'] at l
    linarith
  by_contra! h
  have d := (isPreconnected_Ici (a := (1:ℝ))).image f (show Continuous f by unfold f; fun_prop).continuousOn
  have sub : f '' Ici 1 ⊆ interior A ∪ (closure A)ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact or_iff_not_imp_left.mpr fun n j => h t ht ⟨j,n⟩
  have a₁ : a ∈ interior A :=
    (sub ⟨1,le_rfl,e⟩).resolve_right (not_not.mpr (subset_closure i))
  obtain ⟨z,_,y,b⟩ := d _ _ isOpen_interior isClosed_closure.isOpen_compl sub
    ⟨a,⟨1,le_rfl,e⟩,a₁⟩ ⟨_,⟨_,g,rfl⟩,o⟩
  exact b (subset_closure (interior_subset y))

theorem cone_cover (k : Bornology.IsBounded A) (m : frontier A ⊆ X '' angularCell)
    (U : Space) : A ⊆ cone U X '' (cart '' square) := by
  intro a i
  by_cases j : a = U
  · have y : (0:ℝ) ∈ Icc 0 (2*Real.pi) := ⟨le_rfl,by positivity⟩
    exact ⟨_,⟨((0,0),0),⟨⟨y,y⟩,le_rfl,zero_le_one⟩,rfl⟩,by rw [cart_cone,zero_smul,add_zero,j]⟩
  obtain ⟨s,hs,hs'⟩ := radial_point k i j
  obtain ⟨q,hq,hq'⟩ := m hs'
  have g : 0 < s := zero_lt_one.trans_le hs
  refine ⟨_,⟨(q,s⁻¹),⟨hq,(inv_pos.mpr g).le,inv_le_one_of_one_le₀ hs⟩,rfl⟩,?_⟩
  rw [cart_cone,hq',add_sub_cancel_left,inv_smul_smul₀ g.ne',add_sub_cancel]

end CrossingSize

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
