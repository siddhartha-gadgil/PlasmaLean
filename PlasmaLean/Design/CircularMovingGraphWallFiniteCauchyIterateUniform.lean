/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyIterateGrowth

/-! # A common positive time window at all mesh sizes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff

variable {ι : Type} [Fintype ι] {A : Coeff ι} {E : Profile ι → ℝ} {f : Profile ι}

open March

/-- The energy ceiling can be fixed in advance. The resulting time
window and spatial derivative bounds are independent of the mesh. -/
theorem Advance.grids (e : Advance A E) (a : Localized A)
    (cf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) {R : ℝ} (r : E f < R) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), E f + C*T = R ∧
      ∀ h ∈ Ioc (0:ℝ) 1,
        Grid A f T C h (states A f h) ∧
        ∀ k : ℤ, elapsed h k ≤ T →
          E (states A f h k) ≤ E f + C*elapsed h k ∧ E (states A f h k) ≤ R := by
  obtain ⟨C,p,w⟩ := e.uniform R
  let T := (R-E f)/C
  have t : 0 < T := div_pos (sub_pos.mpr r) p
  have budget : E f + C*T = R := by
    rw [show T = (R-E f)/C from rfl,mul_div_cancel₀ _ p.ne']
    ring
  refine ⟨T,t,C,p,budget,?_⟩
  intro h hh
  have pay : Pays A E h R C := fun u cu ku j => (w u cu ku j h hh).2.2
  have g := growth a cf kf pay p.le budget.le
  have d (k : ℤ) (b : elapsed h k ≤ T) : E (states A f h k) ≤ R :=
    reserve p.le budget.le b (g k b)
  have z := March.regular a cf kf h
  have b (k : ℤ) (q : elapsed h k ≤ T) := w _ (z k).1 (z k).2 (d k q) h hh
  refine ⟨⟨March.initial A f h,?_,?_,fun k => (z k).1,fun k => regular_rhs a (z k).1 h,
    fun k q => (b k q).1,fun k q => (b k q).2.1⟩,fun k q => ⟨g k q,d k q⟩⟩
  · intro k hk x i
    rw [March.forward hk]
    rfl
  · intro k hk x i
    rw [March.backward hk]
    simp only [update,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_mul,sub_eq_add_neg]

theorem Advance.approximate (e : Advance A E) (a : Localized A)
    (cf : ContDiff ℝ ∞ f) (kf : HasCompactSupport f) : Approximable A f := by
  obtain ⟨T,t,C,p,_,g⟩ := e.grids a cf kf (lt_add_one (E f))
  exact ⟨T,t,C,p,fun h q => ⟨_,(g h q).1⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
