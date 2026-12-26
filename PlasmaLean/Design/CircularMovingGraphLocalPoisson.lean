/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphPoissonTwo

/-! # Local recovery away from exterior sources -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newtonian
open Fields Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace Smooth
open Fields.QSRank Forms Vacuum
open scoped RealInnerProductSpace

variable {u f : Space → ℝ} {Ω : Set Space}


/-- The second recovery only samples the first in a ball of radius R.
A margin of 2R suffices for both steps. -/
theorem WeakPoisson.local_two (h : WeakPoisson Ω u f) (l : LocallyIntegrable u volume)
    (cf : ContDiff ℝ 2 f) (kf : HasCompactSupport f) {R : ℝ} (p : 0 < R) :
    ∃ w : Space → ℝ, ContDiff ℝ 2 w ∧
      ∀ᵐ x ∂volume, closedBall x (R+R) ⊆ Ω → u x = w x := by
  let v := recover u f R
  have cv : ContDiff ℝ 1 v := recover_regular l (cf.of_le (by norm_num)) kf p
  refine ⟨recover v f R,recover_regular_two cv cf kf p,?_⟩
  have eq := h.ae l cf.continuous kf p
  filter_upwards [eq] with y hy sub
  have inc : closedBall y R ⊆ Ω := (closedBall_subset_closedBall (by linarith : R ≤ R+R)).trans sub
  have e : (∫ x, u x * scaled G y R x) = ∫ x, v x * scaled G y R x := by
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    by_cases m : dist x y ≤ R
    · have a : closedBall x R ⊆ Ω := by
        intro z hz
        exact sub (mem_closedBall.mpr ((dist_triangle z x y).trans
          (add_le_add (mem_closedBall.mp hz) m)))
      rw [hx a]
    rw [scaled_off (fun _ => outside_G) p (by simpa [dist_eq_norm] using (not_le.mp m).le),
      mul_zero,mul_zero]
  rw [hy inc]
  unfold recover
  rw [e]

theorem WeakPoisson.compact_two (h : WeakPoisson Ω u f) (l : LocallyIntegrable u volume)
    (cf : ContDiff ℝ 2 f) (kf : HasCompactSupport f)
    {S : Set Space} (cp : IsCompact S) (op : IsOpen Ω) (inc : S ⊆ Ω) :
    ∃ w : Space → ℝ, ContDiff ℝ 2 w ∧ ∀ᵐ x ∂volume, x ∈ S → u x = w x := by
  obtain ⟨δ,p,sub⟩ := cp.exists_cthickening_subset_open op inc
  obtain ⟨w,c,e⟩ := h.local_two l cf kf (half_pos p)
  refine ⟨w,c,?_⟩
  filter_upwards [e] with x hx m
  apply hx
  rw [add_halves]
  exact (closedBall_subset_cthickening m δ).trans sub

end Smooth
end PlasmaLean.Circular.CoilControl.Newtonian
