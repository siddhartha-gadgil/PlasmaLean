/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphModalWork

/-! # Continuation of the time-integrated field bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Set MeasureTheory
open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e P de b w : ℝ → V} {R : ℝ → V →L[ℝ] V} {a t M C Λ S : ℝ}

/-- A common constant after bounding √S/L and √(mass × heat) by √Λ. -/
structure WorkBounds (e P de b w : ℝ → V) (C Λ t : ℝ) : Prop where
  sup : ∀ r ∈ Icc 0 t, ‖e r‖ ≤ C * Real.sqrt Λ
  terminal : ‖P t‖ ≤ C * Real.sqrt Λ
  de_sq : modalEnergy de t ≤ C * Λ
  P_sq : modalEnergy P t ≤ C * Λ
  bulk : modalEnergy b t ≤ C * Λ
  wall : (∫ r in Ioc 0 t, ‖w r‖) ≤ C * Real.sqrt Λ

/-- The improvement constant is independent of the proposed threshold M. -/
def workConstant (a C : ℝ) := (4*C^2 + 2*C + a⁻¹*C) / a

theorem ModalWork.improve (h : ModalWork e P de b w R a t) (pt : 0 ≤ t)
    (pa : 0 < a) (pc : 0 ≤ C) (pl : 0 ≤ Λ) (u : WorkBounds e P de b w C Λ t) :
    modalEnergy e t ≤ workConstant a C * Λ := by
  have e1 := h.integrated pt pa u.sup
  have e2 := (le_abs_self _).trans ((abs_real_inner_le_norm (e t) (P t)).trans
    (mul_le_mul (u.sup t ⟨pt,le_rfl⟩) u.terminal (norm_nonneg _) (by positivity)))
  have e3 := mul_le_mul_of_nonneg_left u.wall (show 0 ≤ 2*(C*Real.sqrt Λ) by positivity)
  have e4 := mul_le_mul_of_nonneg_left u.bulk (inv_nonneg.mpr pa.le)
  rw [workConstant,div_mul_eq_mul_div,le_div_iff₀ pa]
  linarith only [e1,e2,e3,e4,u.de_sq,u.P_sq,
    congrArg (fun x : ℝ => C^2*x) (Real.sq_sqrt pl)]

/-- A first crossing would contradict the improved estimate on its own prefix. -/
theorem work_bootstrap (hs : 0 ≤ S) (pa : 0 < a) (pc : 0 ≤ C) (pl : 0 < Λ)
    (gap : workConstant a C < M) (ce : ContinuousOn e (Icc 0 S))
    (step : ∀ t ∈ Icc 0 S, modalEnergy e t ≤ M * Λ →
      ModalWork e P de b w R a t ∧ WorkBounds e P de b w C Λ t) :
    ∀ t ∈ Icc 0 S, modalEnergy e t ≤ workConstant a C * Λ ∧
      ModalWork e P de b w R a t ∧ WorkBounds e P de b w C Λ t := by
  have i : IntervalIntegrable (fun r => ‖e r‖^2) volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
      (((ce.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have c := (i.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)).continuousOn
  rw [uIcc_of_le hs] at c
  have ct : ContinuousOn (modalEnergy e) (Icc 0 S) :=
    c.congr fun _ ht => (intervalIntegral.integral_of_le ht.1).symm
  have zero : modalEnergy e 0 ≤ M * Λ := by
    have p : 0 ≤ M := le_trans (by unfold workConstant; positivity) gap.le
    simpa [modalEnergy] using mul_nonneg p pl.le
  intro t ht
  have lo : modalEnergy e t ≤ M * Λ := by
    by_contra! high
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ht.1
      (ct.mono (Icc_subset_Icc_right ht.2)) ⟨zero,high.le⟩
    obtain ⟨m,v⟩ := step u (Icc_subset_Icc_right ht.2 hu) eq.le
    exact (mul_lt_mul_of_pos_right gap pl).not_ge
      (eq.ge.trans (m.improve hu.1 pa pc pl.le v))
  obtain ⟨m,v⟩ := step t ht lo
  exact ⟨m.improve ht.1 pa pc pl.le v,m,v⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
