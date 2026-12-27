/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnConeWeightTransport

/-! # Finite speed weights supported on contracting spacetime cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal


open Real
variable {T r α : ℝ} {c : Space} {ψ : ℝ × Space → ℝ}

theorem coneHalf_zero (c : Space) {t : ℝ} (α : ℝ) (x : Space) (h : r ≤ ‖x-c‖ + t) :
    coneHalf c r α (t,x) = 0 :=
  le_antisymm (le_of_not_gt (fun p => h.not_gt ((coneHalf_pos c r α (t,x)).mp p)))
    (coneHalf_nonneg _ _ _ _)

theorem reflected_support (c : Space) (r α t : ℝ) (x : Space)
    (h : r ≤ ‖x-c‖ + |t|) : reflectTime (coneHalf c r α) (t,x) = 0 := by
  rcases le_or_gt 0 t with a|a
  · rw [abs_of_nonneg a] at h
    exact (ite_eq_left a).trans (coneHalf_zero c α x h)
  rw [abs_of_neg a] at h
  rw [reflectTime,ite_eq_right (not_le.mpr a),past]
  dsimp only
  rw [coneHalf_zero c α x h,coneHalf_zero (r:=r) (t:=-2*t) c α x (by linarith)]
  ring

theorem reflected_positive (c : Space) (r : ℝ) (pa : 0 ≤ α) (z) :
    0 ≤ reflectTime (coneHalf c r α) z := by
  obtain ⟨t,x⟩ := z
  rw [reflectTime]
  split
  · exact coneHalf_nonneg _ _ _ _
  next h =>
    change ¬0 ≤ t at h
    have b : -t ≤ -2*t := by linarith
    have g := coneHalf_dec (x:=x) (y:=x) c r pa b
      (by rw [sub_self,norm_zero];exact sub_nonneg.mpr b)
    unfold past
    dsimp only
    linarith [coneHalf_nonneg c r α (-t,x)]

theorem reflected_compact (c : Space) (r α : ℝ) :
    HasCompactSupport (reflectTime (coneHalf c r α)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a:=-r) (b:=r)).prod (isCompact_closedBall c r))
  rintro ⟨t,x⟩ h
  have u := lt_of_not_ge (mt (reflected_support c r α t x) h)
  have d := (abs_lt.mp (show |t| < r by linarith [norm_nonneg (x-c)]))
  exact ⟨⟨d.1.le,d.2.le⟩,mem_closedBall_iff_norm.mpr (by linarith [abs_nonneg t])⟩

/-- One simultaneous test for the three Maxwell rays and every kinetic velocity.
The negative time reflection is C¹, nonnegative, and stays inside the original ball. -/
theorem cone_weight (c : Space) (r T : ℝ) (pa : 0 ≤ α) :
    ∃ ψ : ℝ × Space → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ (∀ z, 0 ≤ ψ z) ∧
      (∀ t x, x ∉ ball c r → ψ (t,x) = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x, 0 < ψ (t,x) ↔ ‖x-c‖ + t < r) ∧
      (∀ t ∈ Ioo 0 T, ∀ x v, ‖v‖ ≤ 1 → fderiv ℝ ψ (t,x) (1,v) ≤ -α * ψ (t,x)) ∧
      RayWeight T ψ := by
  let ψ := reflectTime (coneHalf c r α)
  have h : ContDiff ℝ 1 ψ := reflect_smooth (coneHalf_smooth _ _ _)
  have k := reflected_compact c r α
  have p := reflected_positive c r pa
  have d (t) (ht : t ∈ Ioo 0 T) (x v : Space) (hv : ‖v‖ ≤ 1) :
      fderiv ℝ ψ (t,x) (1,v) ≤ -α * ψ (t,x) := by
    have e : ψ =ᶠ[𝓝 (t,x)] coneHalf c r α := by
      filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds ht.1)] with z hz
      exact ite_eq_left (le_of_lt hz)
    rw [e.fderiv_eq,e.eq_of_nhds]
    exact coneHalf_transport _ _ _ _ _ _ hv
  refine ⟨ψ,h,k,p,?_,?_,d,rayWeight_of_transport pa h k p d⟩
  · intro t x hx
    rw [mem_ball_iff_norm,not_lt] at hx
    exact reflected_support c r α t x (hx.trans (le_add_of_nonneg_right (abs_nonneg _)))
  intro t ht x
  simp only [ψ,reflectTime,ite_eq_left ht.1,coneHalf_pos]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column
