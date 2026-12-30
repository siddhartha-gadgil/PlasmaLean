/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedAngularNormal

/-! # Uniform angular test on bounded sets of collision strengths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric RelJump
open Average (Spacetime)
open scoped RealInnerProductSpace ContDiff

variable {m : Fin 6 → ℝ} {b : Symbol} {k : Space → ℝ}

private theorem box_space_op {a : Space → Space → ℝ} (sm : ContDiff ℝ 2 (Function.uncurry a)) (L : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ w : Ray, ∀ x : Space, ‖x‖ ≤ L → ∀ ν h : ℝ, 0 ≤ ν → 0 < h →
      |AngleTest.operator (a w) x ν h| ≤ D * ν * ‖x‖ := by
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space
  let j : Space → Spacetime := fun w => E.symm (0,w)
  have cj : Continuous j := E.symm.continuous.comp (continuous_const.prodMk continuous_id)
  let F := fun (z : Spacetime) => a (E z).2
  have g : ContDiff ℝ 2 (fun z : Spacetime × Space => ((E z.1).2,z.2)) :=
    ((E.contDiff (n:=2)).comp (contDiff_fst (E:=Spacetime) (F:=Space))).snd.prodMk contDiff_snd
  have sf : ContDiff ℝ 2 (Function.uncurry F) := by
    exact sm.comp (f := fun z : Spacetime × Space => ((E z.1).2,z.2)) g
  obtain ⟨D,p,d⟩ := Sample.param_op (f:=F) sf ((isCompact_sphere (0:Space) 1).image cj) L
  refine ⟨D,p,fun w => ?_⟩
  have r := d (j w) (mem_image_of_mem j w.property)
  simpa only [F,j,E.apply_symm_apply] using r

theorem normal_operator_box (pm : ∀ i, 0 < m i) (e : Smooth b)
    (U L : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {α : Fin 6 → ℝ} (_ha : ∀ i, α i ∈ Icc (0:ℝ) U)
      {rate : Fin 6 → ℝ → ℝ} (_law : rate = fun i t => α i / t^3), ∀ i (w : Ray) (p : Space), p ∈ closedBall 0 L → p ≠ 0 →
      ∀ δ > 0, |AngleTest.operator (normal m b i w) p (rate i ‖p‖) δ| ≤ A / ‖p‖^2 := by
  choose D pd d using fun i => box_space_op (normal_smooth pm e i) L
  refine ⟨∑ i, |D i * U|,by positivity,@fun α ha rate law i w p hp np δ pδ => ?_⟩

  have l := mem_closedBall_zero_iff.mp hp
  have u : 0 ≤ rate i ‖p‖ := by rw [law]; exact div_nonneg (ha i).1 (by positivity)
  have v : rate i ‖p‖ ≤ U / ‖p‖^3 := by
    rw [law]
    exact div_le_div_of_nonneg_right (ha i).2 (by positivity)
  have r := d i w p l _ δ u pδ
  have pp := norm_pos_iff.mpr np
  have t : D i * U ≤ ∑ n, |D n * U| := (le_abs_self _).trans
    (Finset.single_le_sum (f:=fun n => |D n * U|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

  refine r.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (pd i))
    pp.le).trans ?_)
  calc
    _ = D i * U / ‖p‖^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right t (by positivity)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
