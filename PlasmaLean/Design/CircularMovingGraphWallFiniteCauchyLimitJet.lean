/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitGradient
public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitClock

/-! # Time evolution of the spatial coordinate derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

private theorem linear_step {g f : Space → ℝ}
    (cg : ContDiff ℝ ∞ g) (cf : ContDiff ℝ ∞ f) (s : ℝ) (w : Word) :
    D w (fun y => g y + s*f y) = fun y => D w g y + s*D w f y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have u := (word_smooth cg w).differentiable (by simp)
    have v := (word_smooth cf w).differentiable (by simp)
    funext x
    rw [D,ih,D,D]
    change fderiv ℝ (D w g + s • D w f) x (coordVec a) = _
    rw [fderiv_add (u x) ((v x).const_smul s),fderiv_const_smul_field]
    rfl

theorem jet_step (g : Grid A f T C h u) (i : ι) (w : Word) :
    Evolves h (fun k => jet (u k) i w x)
      (fun k => jet (rhs A h (u k)) i w x) := by
  intro k
  rcases le_or_gt 0 k with d|d
  · refine ⟨k,⟨le_rfl,by omega⟩,?_⟩
    unfold jet
    simp_rw [g.forward k d]
    rw [linear_step (contDiff_pi.mp (g.smooth k) i) (contDiff_pi.mp (g.rates k) i)]
    ring
  · refine ⟨k+1,⟨by omega,le_rfl⟩,?_⟩
    have p : (fun y => u k y i) =
        fun y => u (k+1) y i + (-(h^2))*rhs A h (u (k+1)) y i := by
      funext y
      simpa only [add_sub_cancel_right,neg_mul,← sub_eq_add_neg] using
        g.backward (k+1) (by omega) y i
    dsimp only [jet]
    rw [p,linear_step (contDiff_pi.mp (g.smooth (k+1)) i)
      (contDiff_pi.mp (g.rates (k+1)) i)]
    ring

theorem jet_estimate (g : Grid A f T C h u) (p : 0 ≤ C)
    {k l : ℤ} (hk : |(k:ℝ)| * h^2 ≤ T) (hl : |(l:ℝ)| * h^2 ≤ T)
    (i : ι) {w : Word} (hw : w.length ≤ 4) (x y : Space) :
    |jet (u l) i w x - jet (u k) i w y| ≤
      C * |node h l - node h k| + 3*C*‖x-y‖ := by
  refine (abs_sub_le _ (jet (u k) i w x) _).trans (add_le_add ?_ ?_)
  · exact (jet_step g i w).lipschitz (fun j hj => g.change j hj w hw i x) hk hl
  · exact jet_distance (g.smooth k) i w p
      (fun a => g.bound k hk (a::w) (by simp; omega) i) x y

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
