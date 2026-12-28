/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedBalance

/-! # Fubini bounds for a compact backwards cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

variable {m : Fin 6 → ℝ} {b : Symbol} {K : Space → ℝ}
    {t L : ℝ} {c : Retarded.Profile} {D : Set Space}

theorem back_cont (t : ℝ) : Continuous (fun y : Ray × Spacetime => back t y.1 y.2) := by
  unfold back
  fun_prop

theorem divergence_cont (pm : ∀ i, 0 < m i) (e : Smooth b) (ck : ContDiff ℝ 1 K)
    (t : ℝ) (i : Fin 6) :
    Continuous (Function.uncurry (fun w y => divergenceTerm m b K t w i y)) := by
  have d := (tangent_smooth pm e i).continuous.comp
    (show Continuous (fun x : Ray × XP => (x.2.2,(x.1:Space))) by fun_prop)
  have g := (tangent_kappa pm e i).comp (show Continuous (fun x : Ray × XP => (x.2.2,x.1))
    by fun_prop)
  have c := (back_cont t).comp (show Continuous (fun x : Ray × XP => (x.1,x.2.1)) by fun_prop)
  exact ((show Continuous (fun x : Ray × XP => t-x.2.1.fst) by fun_prop).mul
    (((ck.continuous_fderiv one_ne_zero).comp c).clm_apply d)).add ((ck.continuous.comp c).mul g)

theorem light_cont (cc : ∀ i, Continuous (c i)) (e : Smooth b) (ck : ContDiff ℝ 1 K)
    (t : ℝ) (i : Fin 6) :
    Continuous (Function.uncurry (fun w : Ray => test (Retarded.light K t w c b) i)) := by
  have h := (back_cont t).comp (show Continuous (fun x : Ray × XP => (x.1,x.2.1)) by fun_prop)
  have j := (e i).continuous.comp
    (show Continuous (fun x : Ray × XP => ((x.1:Space),x.2.2)) by fun_prop)
  exact ((ck.continuous.comp h).mul ((cc i).comp (continuous_snd.comp continuous_snd))).add
    ((show Continuous (fun x : Ray × XP => t-x.2.1.fst) by fun_prop).mul
      (((ck.continuous_fderiv one_ne_zero).comp h).clm_apply j))

theorem phase_box (t L : ℝ) (cp : IsCompact D) :
    ∃ S : Set XP, IsCompact S ∧ ∀ᵐ y ∂sectionMeasure t D (closedBall 0 L), y ∈ S := by
  obtain ⟨E,k,sub⟩ := Comparison.section_box t cp
  refine ⟨_,k.prod (isCompact_closedBall 0 L),?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (section_meas t cp.measurableSet)),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_closedBall)] with y a p
  exact ⟨sub a,p⟩

theorem ray_int {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [SFinite μ]
    {g : X → ℝ} (hg : Integrable g μ)
    {f : Ray → X → ℝ} (h : Continuous (Function.uncurry f))
    (loc : ∃ S : Set X, IsCompact S ∧ ∀ᵐ y ∂μ, y ∈ S) :
    Integrable (fun z : Ray × X => g z.2 * f z.1 z.2) (sphereLaw.prod μ) ∧
      ∀ w, Integrable (fun y => g y * f w y) μ := by
  obtain ⟨S,cp,b⟩ := loc
  obtain ⟨B,j⟩ := ((isCompact_univ (X:=Ray)).prod cp).exists_bound_of_continuousOn h.continuousOn
  constructor
  · refine (hg.comp_snd sphereLaw).mul_bdd h.aestronglyMeasurable (c:=B) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae b] with z hz
    exact j z ⟨mem_univ _,hz⟩
  intro w
  exact hg.mul_bdd (h.comp (continuous_const (y:=w) |>.prodMk continuous_id)).aestronglyMeasurable
    (c:=B) (b.mono fun x hx => j (w,x) ⟨mem_univ _,hx⟩)

theorem integral_divergence (pm : ∀ i, 0 < m i) (e : Smooth b) (ck : ContDiff ℝ 1 K)
    (cp : IsCompact D) {F : Slots ℝ}
    (f : ∀ i, Integrable (F i) (sectionMeasure t D (closedBall 0 L))) :
    (∫ w : Ray, ∑ i, ∫ y, F i y * divergenceTerm m b K t w i y
      ∂sectionMeasure t D (closedBall 0 L) ∂sphereLaw) = 0 := by
  have j := fun i => (ray_int (f i) (divergence_cont pm e ck t i) (phase_box t L cp)).1
  rw [integral_finsetSum _ (fun i _ => (j i).integral_prod_left)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_integral_swap (j i)]
  simp_rw [integral_const_mul,cancel pm e ck,mul_zero]
  simp

theorem flux_identity (pm : ∀ i, 0 < m i) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (ck : ContDiff ℝ 1 K)
    (cp : IsCompact D) {F Q : Slots ℝ} {G : Slots Space} {rate : Fin 6 → ℝ → ℝ}
    (f : ∀ i, Integrable (F i) (sectionMeasure t D (closedBall 0 L)))
    (h : Balance t L D m rate F Q G b K) :
    flux t L D F c b K =
      ∫ w : Ray, ∑ i, ∫ y, K (back t w y.1) * residue m rate F Q G c b t w i y
        ∂sectionMeasure t D (closedBall 0 L) ∂sphereLaw := by
  have l := fun i => ray_int (f i) (light_cont cc e ck t i) (phase_box t L cp)
  have j := fun i => ray_int (f i) (divergence_cont pm e ck t i) (phase_box t L cp)
  unfold flux
  rw [← sub_zero (∫ w : Ray, _ ∂sphereLaw),← integral_divergence pm e ck cp f,
    ← integral_sub (integrable_finsetSum _ fun i _ => (l i).1.integral_prod_left)
      (integrable_finsetSum _ fun i _ => (j i).1.integral_prod_left)]
  apply integral_congr_ae
  filter_upwards with w
  rw [← sub_zero (_ - _),← (h w).2,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  erw [← integral_sub ((l i).2 w) ((j i).2 w),← integral_sub
    (((l i).2 w).sub ((j i).2 w)) ((h w).1 i)]
  exact integral_congr_ae (ae_of_all _ fun y => decompose pm e ck rate F Q G c t w i y)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
