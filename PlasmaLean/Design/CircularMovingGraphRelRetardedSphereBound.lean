/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSphereIntegrable

/-! # Integration by parts on the retarded sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric
open scoped RealInnerProductSpace ContDiff

variable {m : Fin 6 → ℝ} {b : Symbol} {k : Space → ℝ} {L C : ℝ} {f : Total}

open Rel.Kernel.Local.Reaction

/-- The bound is uniform in the width of a normalized kernel and in the ray displacement. -/
theorem tangent_phase_bound (pm : ∀ i, 0 < m i) (e : Smooth b) (C L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {k : Space → ℝ}, Integrable k → (∫ x, |k x|) ≤ 1 →
      ∀ {f : Total}, Box C f → (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0) →
      ∀ (r : ℝ) (w : Ray), (∫ z : Phase, ‖f z * (k (z.1-r • (w:Space)) *
        kappa (tangent m b z.2.1 z.2.2) w)‖ ∂ν) ≤ M := by
  obtain ⟨A,p,h⟩ := tangent_bounds pm e L
  refine ⟨Species.μ.real (allSlots L) * (|C| * A),by positivity,?_⟩
  intro k ik nk f box off r w
  have me : MeasurableSet (allSlots L) := MeasurableSet.univ.prod measurableSet_closedBall
  have i : IntegrableOn (fun _ => |C| * A) (allSlots L) Species.μ :=
    integrableOn_const (allSlots_finite L)
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
    ((ik.abs.comp_sub_right (r • (w:Space))).mul_prod (i.integrable_indicator me)) ?_).trans ?_
  · filter_upwards [off,box] with z hz bz
    by_cases l : z.2.2 ∈ closedBall (0:Space) L
    · rw [indicator_of_mem (show z.2 ∈ allSlots L from ⟨mem_univ _,l⟩),norm_mul,norm_mul,
        Real.norm_of_nonneg bz.1,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (mul_le_mul (bz.2.trans (le_abs_self C)) (mul_le_mul_of_nonneg_left
        (h _ _ (mem_closedBall_zero_iff.mp l) w).2 (abs_nonneg _)) (by positivity)
        (abs_nonneg _)).trans (by ring_nf; exact le_rfl)
    simp [hz l,indicator_of_notMem (show z.2 ∉ allSlots L from fun g => l g.2)]
  change (∫ z : Phase, |k (z.1 - r • (w:Space))| *
    (allSlots L).indicator (fun _ => |C| * A) z.2 ∂volume.prod Species.μ) ≤ _
  rw [integral_prod_mul (fun x => |k (x - r • (w:Space))|),
    integral_sub_right_eq_self (fun x => |k x|),integral_indicator me,setIntegral_const,smul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) nk

/-- No derivative norm of the mollifier enters the integrated retarded bound. -/
theorem tangent_uniform (pm : ∀ i, 0 < m i) (e : Smooth b) (C L : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {k : Space → ℝ}, ContDiff ℝ 1 k → HasCompactSupport k →
      (∫ x, |k x|) ≤ 1 → ∀ {f : Total}, Box C f →
      (∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0) → ∀ r : ℝ,
      |∫ w : Ray, ∫ z : Phase, f z * (r *
        fderiv ℝ k (z.1-r • (w:Space)) (tangent m b z.2.1 z.2.2 w)) ∂ν ∂sphereLaw| ≤ M := by
  obtain ⟨M,p,h⟩ := tangent_phase_bound pm e C L
  refine ⟨sphereLaw.real univ * M,by positivity,?_⟩
  intro k ck hk nk f box off r
  rw [tangent_phase_parts pm e ck hk off r,abs_neg,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const M) ?_).trans ?_
  · filter_upwards with w
    exact (norm_integral_le_integral_norm _).trans
      (h (ck.continuous.integrable_of_hasCompactSupport hk) nk box off r w)
  rw [integral_const,smul_eq_mul]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
