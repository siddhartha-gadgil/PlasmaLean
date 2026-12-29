/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitContinuity

/-! # Consistency of centered spatial differences -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

/-- The centered difference is the exact spatial directional derivative
at an intermediate point of the corresponding grid profile. -/
theorem centered_mvt {u : Profile ι} (c : ContDiff ℝ ∞ u) (ph : 0 < h)
    (a : Fin 3) (i : ι) (w : Word) (x : Space) :
    ∃ r ∈ Ioo (-h) h, jet u i (a::w) (x + r • coordVec a) =
      centered h a (jet u i w) x := by
  have d (r : ℝ) : HasDerivAt (fun s => x + s • coordVec a) (coordVec a) r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (coordVec a)).const_add x
  have e (r : ℝ) : HasDerivAt (fun s => jet u i w (x + s • coordVec a))
      (jet u i (a::w) (x + r • coordVec a)) r := by
    have z := (jet_deriv c i w _).comp_hasDerivAt r (d r)
    rw [gradient_coord] at z
    exact z
  obtain ⟨r,m,u⟩ := exists_hasDerivAt_eq_slope
    (fun s => jet u i w (x + s • coordVec a))
    (fun s => jet u i (a::w) (x + s • coordVec a)) (neg_lt_self ph)
    (continuous_iff_continuousAt.mpr fun r => (e r).continuousAt).continuousOn
    (fun r _ => e r)
  refine ⟨r,m,?_⟩
  rw [neg_smul,← sub_eq_add_neg,sub_neg_eq_add,← two_mul] at u
  exact u

theorem centered_error (g : Grid A f T C h u) (p : 0 ≤ C)
    {k : ℤ} (hk : |(k:ℝ)| * h^2 ≤ T) (ph : 0 < h) (a : Fin 3)
    (i : ι) {w : Word} (hw : w.length ≤ 3) (x : Space) :
    dist (jet (u k) i (a::w) x) (centered h a (jet (u k) i w) x) ≤
      3*C*(h*‖coordVec a‖) := by
  obtain ⟨r,hr,b⟩ := centered_mvt (g.smooth k) ph a i w x
  rw [← b,Real.dist_eq]
  refine (jet_distance (g.smooth k) i (a::w) p
    (fun j => g.bound _ hk (j::a::w) (by simp; omega) i) x _).trans ?_
  rw [← dist_eq_norm_sub,dist_comm,dist_eq_norm_sub,add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (abs_lt.mpr hr).le (norm_nonneg _)) (by positivity)

namespace Family

variable (g : Family A f T C) {w : Word}

theorem centered_joint {α : Type*} {l : Filter α} {H R : α → ℝ} {X : α → Space}
    (i : ι) (a : Fin 3) (hw : w.length ≤ 3) (ht : |t| < T)
    (hh : Tendsto H l fine) (r : Tendsto R l (𝓝 t)) (y : Tendsto X l (𝓝 x)) :
    Tendsto (fun z => centered (H z) a (jet (g.sample (H z) (R z)) i w) (X z)) l
      (𝓝 (g.value i (a::w) t x)) := by
  apply (g.joint i (w := a::w) (by simp; omega) ht hh r y).congr_dist
  have z : Tendsto H l (𝓝 0) := mesh_zero.comp hh
  have d := (z.mul_const ‖coordVec a‖).const_mul (3*C)
  rw [zero_mul,mul_zero] at d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hh.eventually g.grid,hh.eventually mesh_pos,node_inside hh r ht]
    with z p ph k
  exact centered_error p g.cap.le k ph a i hw (X z)

end Family

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
