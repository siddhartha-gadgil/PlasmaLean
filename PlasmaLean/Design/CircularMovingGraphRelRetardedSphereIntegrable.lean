/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSphereSymbol

/-! # Integration by parts on the retarded sphere -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup MaxwellGroup.Kirchhoff Metric
open scoped RealInnerProductSpace ContDiff

variable {m : Fin 6 → ℝ} {b : Symbol} {k : Space → ℝ} {L C : ℝ} {f : Total}

theorem sphere_integrable
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0)
    {a : Ray → Phase → ℝ} (me : Measurable (Function.uncurry a)) {B : ℝ}
    (bnd : ∀ w z, ‖z.2.2‖ ≤ L → ‖a w z‖ ≤ B) :
    Integrable (Function.uncurry (fun w z => f z * a w z)) (sphereLaw.prod ν) := by
  have i := (L1.integrable_coeFn f).comp_snd sphereLaw
  refine (i.norm.mul_const |B|).mono' (i.aestronglyMeasurable.mul me.aestronglyMeasurable) ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=sphereLaw)).ae off] with z hz
  by_cases h : z.2.2.2 ∈ closedBall (0:Space) L
  · simp only [Function.uncurry]
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
      ((bnd _ _ (mem_closedBall_zero_iff.mp h)).trans (le_abs_self _)) (norm_nonneg _))
  simp [Function.uncurry,hz h]

theorem sphere_integrands (pm : ∀ i, 0 < m i) (e : Smooth b)
    (ck : ContDiff ℝ 1 k) (hk : HasCompactSupport k)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0) (r : ℝ) :
    Integrable (Function.uncurry (fun (w : Ray) (z : Phase) => f z *
      (r * fderiv ℝ k (z.1-r • (w:Space)) (tangent m b z.2.1 z.2.2 w)))) (sphereLaw.prod ν) ∧
    Integrable (Function.uncurry (fun (w : Ray) (z : Phase) => f z *
      (k (z.1-r • (w:Space)) * kappa (tangent m b z.2.1 z.2.2) w))) (sphereLaw.prod ν) := by
  obtain ⟨M,p,h⟩ := tangent_bounds pm e L
  have g : Continuous (fun z : Ray × Phase => z.2.1-r • (z.1:Space)) := by fun_prop
  have j : Continuous (fun z : Ray × Phase => (z.2.2.1,z.2.2.2,z.1)) := by fun_prop
  have a : Continuous (fun z : Fin 6 × Space × Ray => tangent m b z.1 z.2.1 z.2.2) :=
    continuous_prod_of_discrete_left.mpr fun i =>
      (tangent_smooth pm e i).continuous.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have d : Continuous (fun z : Fin 6 × Space × Ray => kappa (tangent m b z.1 z.2.1) z.2.2) :=
    continuous_prod_of_discrete_left.mpr (tangent_kappa pm e)
  constructor
  · obtain ⟨B,t⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (ck.continuous_fderiv one_ne_zero)
    apply sphere_integrable off (B:=‖r‖*(B*M))
    · exact (continuous_const.mul (((ck.continuous_fderiv one_ne_zero).comp g).clm_apply
        (a.comp j))).measurable
    intro w z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ k _).le_opNorm _).trans
      (mul_le_mul (t _) (h _ _ hz w).1 (norm_nonneg _) ((norm_nonneg _).trans (t 0)))) (norm_nonneg _)
  obtain ⟨B,t⟩ := hk.exists_bound_of_continuous ck.continuous
  apply sphere_integrable off (B:=B*M)
  · exact ((ck.continuous.comp g).mul (d.comp j)).measurable
  intro w z hz
  rw [norm_mul]
  exact mul_le_mul (t _) (h _ _ hz w).2 (norm_nonneg _) ((norm_nonneg _).trans (t 0))

theorem tangent_phase_parts (pm : ∀ i, 0 < m i) (e : Smooth b)
    (ck : ContDiff ℝ 1 k) (hk : HasCompactSupport k)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f z = 0) (r : ℝ) :
    (∫ w : Ray, ∫ z : Phase, f z * (r *
      fderiv ℝ k (z.1-r • (w:Space)) (tangent m b z.2.1 z.2.2 w)) ∂ν ∂sphereLaw) =
    -∫ w : Ray, ∫ z : Phase, f z *
      (k (z.1-r • (w:Space)) * kappa (tangent m b z.2.1 z.2.2) w) ∂ν ∂sphereLaw := by
  obtain ⟨u,v⟩ := sphere_integrands pm e ck hk off r
  rw [integral_integral_swap u,integral_integral_swap v,← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  rw [integral_const_mul,tangent_parts pm e ck,mul_neg]
  congr 1
  rw [integral_const_mul (f z)]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded
