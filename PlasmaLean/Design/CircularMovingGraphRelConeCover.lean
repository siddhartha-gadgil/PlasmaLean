/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConePatch

/-! # Uniform squared-distance density bounds on surface charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace ConeGeometry

def band (F : Plane → Space) (X : Space) (a b : ℝ) :=
  {x | ‖F x-X‖^2 ∈ Ioc a b}

theorem cover (F : Plane → Space) (c : ContDiff ℝ 2 F)
    (inj : ∀ z, Function.Injective (fderiv ℝ F z)) (S : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ X : Space, ∀ a b : ℝ,
      a ≤ b → b ≤ S^2/L^2 →
      volume.real (angularCell ∩ band F X a b) ≤ C*(b-a) := by
  choose r ε m pr pe pm g using fun z => patch c z (inj z)
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨T,_,h⟩ := cp.elim_nhds_subcover (fun z => closedBall z (r z))
    (fun _ _ => closedBall_mem_nhds _ (pr _))
  have es : ∀ᶠ L : ℝ in atTop, ∀ z ∈ T, S^2/L^2 ≤ (ε z)^2 := by
    rw [eventually_all_finset]
    intro z _
    have t : Tendsto (fun L : ℝ => S^2/L^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    exact (t.eventually (gt_mem_nhds (pow_pos (pe z) 2))).mono fun _ e => e.le
  refine ⟨∑ z ∈ T, 2 * factor (m z),Finset.sum_nonneg (fun z _ => ?_),?_⟩
  · have j := pm z
    unfold factor
    positivity
  filter_upwards [es] with L e X a b ab bl
  let Y := fun z => closedBall z (r z) ∩ band F X a b
  have sub : angularCell ∩ band F X a b ⊆ ⋃ z ∈ T, Y z := by
    rintro x ⟨j,l⟩
    obtain ⟨z,d⟩ := mem_iUnion.mp (h j)
    obtain ⟨t,v⟩ := mem_iUnion.mp d
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨t,v,l⟩⟩
  have finite : volume (⋃ z ∈ T, Y z) ≠ ⊤ := by
    have k : IsCompact (⋃ z ∈ T, closedBall z (r z)) :=
      T.finite_toSet.isCompact_biUnion (fun z _ => isCompact_closedBall ..)
    exact ((measure_mono (iUnion₂_mono (fun z _ => inter_subset_left))).trans_lt
      k.measure_lt_top).ne
  refine (measureReal_mono sub finite).trans ((measureReal_biUnion_finset_le T Y).trans ?_)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro z hz
  by_cases k : (Y z).Nonempty
  · obtain ⟨x,j,l⟩ := k
    have q : ‖F x-X‖ ≤ ε z := le_of_sq_le_sq
      (l.2.trans (bl.trans (e z hz))) (pe z).le
    exact (g z X ⟨x,j,q⟩).annulus (pm z) (convex_closedBall ..) (isCompact_closedBall ..)
      ⟨z,mem_closedBall_self (pr z).le⟩ (by have := c.continuous; fun_prop) ab
  rw [not_nonempty_iff_eq_empty.mp k,measureReal_empty]
  have j := pm z
  unfold factor
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ab)

end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
