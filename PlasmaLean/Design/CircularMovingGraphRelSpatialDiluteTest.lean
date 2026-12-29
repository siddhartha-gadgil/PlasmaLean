/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiluteProbe

/-! # Dilation of a spatial test with arbitrary momentum weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k R t : ℝ} {W : Set Space}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {f : PhaseMoment.Field G} {a : Space → G →L[ℝ] ℝ}

omit [CompleteSpace G] [SecondCountableTopology G] in
theorem major (k n : ℝ) (j : Major R f) : Major R (pull k n f) := by
  obtain ⟨d,o,h⟩ := j.bound
  have m : Measurable (fun z : (ℝ × Space) × Space =>
      ((z.1.1/k,back k z.1.2),z.2)) :=
    ((measurable_fst.fst.div_const k).prodMk
      ((back_meas k).comp measurable_fst.snd)).prodMk measurable_snd
  refine ⟨(j.meas.comp m).const_smul n,fun p => ‖n‖ * d p,o.const_mul _,fun s x => ?_⟩
  filter_upwards [h (s/k) (back k x)] with p hp
  rw [pull,norm_smul]
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

theorem tested_pull (p : 0 < k) (n : ℝ) (j : Major R f) (ca : Continuous a)
    (ka : HasCompactSupport a) (t : ℝ) :
    tested R (pull k n f) a t =
      k^3 * n * tested R f (fun x => a (k • x)) (t/k) := by
  have c : Continuous (fun x : Space => a (k • x)) :=
    ca.comp (by fun_prop : Continuous (fun x : Space => k • x))
  have q : HasCompactSupport (fun x : Space => a (k • x)) :=
    ka.comp_homeomorph (Homeomorph.smulOfNeZero k p.ne' : Space ≃ₜ Space)
  let F : Space → ℝ := fun x => a (k • x) (mean R f (t/k) x)
  have e : (∫ x, F (back k x)) = k^3 * ∫ x, F x := by
    unfold back
    rw [Measure.integral_comp_inv_smul_of_nonneg volume F p.le,smul_eq_mul]
    simp [Space]
  rw [(major k n j).test ca ka,j.test c q,mul_comm (k^3),mul_assoc]
  change _ = n * (k^3 * ∫ x, F x)
  rw [← e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold mean pull F
  rw [integral_smul,map_smul,smul_eq_mul,show k • back k x = x from smul_inv_smul₀ p.ne' x]
  rfl

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
