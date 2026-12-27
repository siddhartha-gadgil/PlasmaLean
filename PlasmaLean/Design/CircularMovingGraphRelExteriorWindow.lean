/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelExteriorMoment

/-! # Local Kato inequality on arbitrary prefixes with prescribed forces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}

variable {ψ : ℝ × Space → ℝ} {Y : Profile}

theorem comparator (sy : ∀ i, HasCompactSupport (Y i))
    (cy : ∀ i, ContDiff ℝ 1 (Y i)) (s : HasCompactSupport ψ) :
    ∃ χ : Weight, (∀ i, ContDiff ℝ 1 (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      ∀ t x, ψ (t,x) ≠ 0 → Matches χ Y t x := by
  obtain ⟨A,hA⟩ := (s.isCompact.image continuous_snd).isBounded.subset_closedBall 0
  let B : ContDiffBump (0:Space) := ⟨|A|+1,|A|+2,by positivity,by linarith⟩
  let χ : Weight := fun i z => B z.2.1 * Y i (z.1,z.2.2)
  refine ⟨χ,fun i => (B.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
    ((cy i).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))),?_,?_⟩
  · intro i
    let F := fun z : Space × ℝ × Space => (z.2.1,z.1,z.2.2)
    have cf : Continuous F := by unfold F; fun_prop
    apply HasCompactSupport.of_support_subset_isCompact
      ((B.hasCompactSupport.isCompact.prod (sy i).isCompact).image cf)
    intro z hz
    exact ⟨(z.2.1,z.1,z.2.2),⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩,rfl⟩
  intro t x hx i p
  have hb : x ∈ ball 0 B.rIn := mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp (hA ⟨(t,x),subset_tsupport _ hx,rfl⟩)).trans_lt
      ((le_abs_self A).trans_lt (lt_add_one _)))
  filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually
    (B.eventuallyEq_one_of_mem_ball hb)] with z h
  simp only [χ,Function.comp_apply] at *
  change B z.2.1 = 1 at h
  rw [h,one_mul]

theorem radial_window (R : ℝ) :
    ∃ w : Space → ℝ, ContDiff ℝ 1 w ∧ HasCompactSupport w ∧ (∀ p, w p ∈ Icc 0 1) ∧
      (∀ p q, ‖p‖ = ‖q‖ → w p = w q) ∧ ∀ p, ‖p‖ ≤ R → w =ᶠ[𝓝 p] fun _ => 1 := by
  let B : ContDiffBump (0:ℝ) := ⟨R^2+1,R^2+2,by positivity,by linarith⟩
  let w := fun p : Space => B (‖p‖^2)
  have c : ContDiff ℝ 1 (fun p : Space => ‖p‖^2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  refine ⟨w,B.contDiff.comp c,?_,fun p => ⟨B.nonneg,B.le_one⟩,
    fun p q h => by simp [w,h],?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0:Space) (R^2+2))
    intro z hz
    have g : ‖z‖^2 ∈ Function.support B := hz
    rw [B.support_eq,mem_ball_zero_iff,Real.norm_of_nonneg (sq_nonneg _)] at g
    change ‖z‖^2 < R^2+2 at g
    exact mem_closedBall_zero_iff.mpr (by nlinarith [sq_nonneg (‖z‖-1)])
  intro p hp
  have g : ‖p‖^2 ∈ ball 0 B.rIn := by
    rw [mem_ball_zero_iff,Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans_lt (lt_add_one _)
  exact c.continuous.continuousAt.eventually (B.eventuallyEq_one_of_mem_ball g)

theorem window (R : ℝ) (c : ContDiff ℝ 1 ψ) (s : HasCompactSupport ψ) (pos : ∀ z, 0 ≤ ψ z) :
    ∃ φ : Weight, (∀ i, ContDiff ℝ 1 (φ i)) ∧ (∀ i, HasCompactSupport (φ i)) ∧
      (∀ t, Cut φ (fun x => ψ (t,x)) t R) ∧
      (∀ t i x p q, ‖p‖ = ‖q‖ → φ i (t,x,p) = φ i (t,x,q)) ∧
      ∀ i t x p, ‖p‖ ≤ R → φ i =ᶠ[𝓝 (t,x,p)] fun z => ψ (z.1,z.2.1) := by
  obtain ⟨w,cw,sw,b,r,k⟩ := radial_window R
  let φ : Weight := fun _ z => ψ (z.1,z.2.1) * w z.2.2
  refine ⟨φ,fun i => (c.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).mul
    (cw.comp (contDiff_snd.comp contDiff_snd)),?_,?_,fun t i x p q h => by simp [φ,r _ _ h],?_⟩
  · intro i
    let F := fun z : (ℝ × Space) × Space => (z.1.1,z.1.2,z.2)
    have cf : Continuous F := by unfold F; fun_prop
    apply HasCompactSupport.of_support_subset_isCompact
      ((s.isCompact.prod sw.isCompact).image cf)
    intro z hz
    exact ⟨((z.1,z.2.1),z.2.2),⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩,rfl⟩
  · intro t
    refine ⟨fun x => pos _,fun z => ⟨mul_nonneg (pos _) (b _).1,
      mul_le_of_le_one_right (pos _) (b _).2⟩,?_⟩
    intro z hz
    simp [eval,φ,(k _ hz).eq_of_nhds]
  intro i t x p hp
  filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.eventually (k p hp)] with z hz
  simp only [φ,Function.comp_apply] at *
  rw [hz,mul_one]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
