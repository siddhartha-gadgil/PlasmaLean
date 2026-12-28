/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialEquation
public import PlasmaLean.Design.CircularMovingGraphRelSpatialUnits

/-! # Unit transfer of phase tests and spatial derivatives -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
def meterSet (W : Set Space) := (fun x => SI.light • x) ⁻¹' W

def back (x : Space) := SI.light⁻¹ • x

def restore {G : Type} [SMul ℝ G] (n : ℝ) (f : PhaseMoment.Field G) :
    PhaseMoment.Field G := fun t x p => n • f t (back x) p

theorem back_meas : Measurable back := by unfold back; fun_prop

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {R t : ℝ} {f : PhaseMoment.Field G} {a : Space → G →L[ℝ] ℝ}

omit [CompleteSpace G] [SecondCountableTopology G] in
theorem major_restore (n : ℝ) (j : Major R f) : Major R (restore n f) := by
  obtain ⟨d,k,h⟩ := j.bound
  refine ⟨(j.meas.comp ((measurable_fst.fst.prodMk
    (back_meas.comp measurable_fst.snd)).prodMk measurable_snd)).const_smul n,
    fun p => ‖n‖ * d p,k.const_mul _,fun s x => ?_⟩
  filter_upwards [h s (back x)] with p hp
  rw [restore,norm_smul]
  exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)

theorem restore_test (n : ℝ) (j : Major R f) (ca : Continuous a)
    (ka : HasCompactSupport a) (t : ℝ) :
    PhaseMoment.tested R (restore n f) a t =
      SI.light^3 * n * PhaseMoment.tested R f (fun x => a (SI.light • x)) t := by
  have c : Continuous (fun x : Space => a (SI.light • x)) :=
    ca.comp (by fun_prop : Continuous (fun x : Space => SI.light • x))
  have k : HasCompactSupport (fun x : Space => a (SI.light • x)) :=
    ka.comp_homeomorph (Homeomorph.smulOfNeZero SI.light light_pos.ne' : Space ≃ₜ Space)
  let F : Space → ℝ := fun x => a (SI.light • x) (mean R f t x)
  have q : (∫ x, F (back x)) = SI.light ^ 3 * ∫ x, F x := by
    unfold back
    rw [Measure.integral_comp_inv_smul_of_nonneg volume F light_pos.le,smul_eq_mul]
    simp [Space]
  rw [(major_restore n j).test ca ka,j.test c k,mul_comm (SI.light^3),mul_assoc]
  change _ = n * (SI.light^3 * ∫ x, F x)
  rw [← q,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold mean restore F
  rw [integral_smul,map_smul,smul_eq_mul,show SI.light • back x = x from
    smul_inv_smul₀ light_pos.ne' x]
  rfl

def spatialTest (a : Space → ℝ) := fun x => a (SI.light • x)

theorem test_scale {a : Space → ℝ} (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    {W : Set Space} (wa : tsupport a ⊆ W) :
    ContDiff ℝ ∞ (spatialTest a) ∧ HasCompactSupport (spatialTest a) ∧
    tsupport (spatialTest a) ⊆ meterSet W ∧
    (∀ x, fderiv ℝ (spatialTest a) x = SI.light • fderiv ℝ a (SI.light • x)) := by
  have c : Continuous (fun x : Space => SI.light • x) := by fun_prop
  refine ⟨ca.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Space => SI.light • x)),
    ka.comp_homeomorph (Homeomorph.smulOfNeZero SI.light light_pos.ne' : Space ≃ₜ Space),?_,?_⟩
  · apply Subset.trans _ (preimage_mono wa)
    exact closure_minimal (fun _ hx => subset_tsupport a hx) ((isClosed_tsupport a).preimage c)
  intro x
  have d : fderiv ℝ (spatialTest a) x = _ :=
    ((ca.differentiable (by simp) (SI.light • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul SI.light)).fderiv
  rw [d]
  ext p
  simp

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
