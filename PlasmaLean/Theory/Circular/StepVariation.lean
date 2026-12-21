/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.SegmentTaylor
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Quadratic variation of an action under a tangent step -/

public section
namespace PlasmaLean.Circular
open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem flat_step {a : ℝ} {G : ℝ × ℝ × E → ℝ}
    (cg : ContDiffAt ℝ 2 G (0,a,0))
    (flat : ∀ᶠ x in 𝓝 (a,(0:E)), HasDerivAt (fun t : ℝ => G (t,x)) 0 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 ((0:ℝ),a,(0:E)), |G x - G (0,x.2)| ≤ C*x.1^2 := by
  let p : ℝ × ℝ × E := (0,a,0)
  let H := fderiv ℝ (fderiv ℝ G)
  have c₁ : ContDiffAt ℝ 1 (fderiv ℝ G) p := cg.fderiv_right (by norm_num)
  have c₂ : ContDiffAt ℝ 0 H p := c₁.fderiv_right (by norm_num)
  let C := ‖H p‖ + 1
  have cp : 0 < C := by unfold C; positivity
  have ch : ContinuousAt (fun x => ‖H x‖) p := by
    have c : ContinuousAt H p := c₂.continuousAt
    exact ContinuousAt.norm (f := H) c
  have h : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 2 G y ∧ ‖H y‖ < C :=
    (cg.eventually (by norm_num)).and
      (ch.eventually (gt_mem_nhds (show ‖H p‖ < C by unfold C; simp)))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨C,cp,?_⟩
  have ts : Tendsto Prod.snd (𝓝 p) (𝓝 (a,(0:E))) := continuousAt_snd
  filter_upwards [Metric.ball_mem_nhds p hr,ts.eventually flat] with x hx hd
  let y : ℝ × ℝ × E := (0,x.2)
  let u : ℝ × ℝ × E := (x.1,0)
  have line (t : ℝ) (ht : t ∈ Icc 0 1) :
      ContDiffAt ℝ 2 G (y+t • u) ∧ ‖H (y+t • u)‖ < C := by
    apply sub
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hx ⊢
    simp only [p,Real.dist_eq,sub_zero] at hx
    simp only [y,u,p,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,
      add_zero,zero_add,smul_eq_mul,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ht.1]
    exact ⟨lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) hx.1,hx.2⟩
  have c0 : ContDiffAt ℝ 2 G y := by simpa using (line 0 (left_mem_Icc.mpr zero_le_one)).1
  have du : HasDerivAt (fun t : ℝ => (t,x.2)) ((1:ℝ),(0:ℝ × E)) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x.2)
  have e := ((c0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 du).unique hd
  have zero : fderiv ℝ G y u = 0 := by
    rw [show u = x.1 • ((1:ℝ),(0:ℝ × E)) by simp [u],map_smul,e,smul_zero]
  obtain ⟨t,ht,eq⟩ := segment_taylor (fun t ht => (line t ht).1)
  rw [zero,sub_zero,show y+u=x by ext <;> simp [y,u]] at eq
  rw [eq,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have normu : ‖u‖ = |x.1| := by simp [u,Prod.norm_def]
  have bound := (line t (Ioo_subset_Icc_self ht)).2.le
  have b : |H (y+t • u) u u| ≤ C*‖u‖*‖u‖ :=
    ((H (y+t • u) u).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (((H (y+t • u)).le_opNorm u).trans (mul_le_mul_of_nonneg_right bound
        (norm_nonneg _))) (norm_nonneg _))
  rw [normu,mul_assoc,← sq,sq_abs] at b
  exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans b

theorem action_variation {a : ℝ} {J : ℝ × E → ℝ} {F : ℝ × ℝ × E → E}
    (cj : ContDiffAt ℝ 2 J (a,0)) (cf : ContDiffAt ℝ 2 F (0,a,0))
    (base : ∀ᶠ x in 𝓝 (a,(0:E)), F (0,x) = x.2)
    (tan : ∀ᶠ x in 𝓝 (a,(0:E)),
      fderiv ℝ (fun y => J (x.1,y)) x.2 (fderiv ℝ F (0,x) (1,0)) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 ((0:ℝ),a,(0:E)), |J (x.2.1,F x) - J x.2| ≤ C*x.1^2 := by
  let G := fun x : ℝ × ℝ × E => J (x.2.1,F x)
  have cg : ContDiffAt ℝ 2 G (0,a,0) := by
    have c : ContDiffAt ℝ 2 J (a,F (0,a,0)) := by rw [base.self_of_nhds]; exact cj
    exact c.comp (f := fun x : ℝ × ℝ × E => (x.2.1,F x)) _ (contDiffAt_snd.fst.prodMk cf)
  have ts : Tendsto (fun x : ℝ × E => ((0:ℝ),x)) (𝓝 (a,0)) (𝓝 (0,a,0)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have flat : ∀ᶠ x in 𝓝 (a,(0:E)), HasDerivAt (fun t : ℝ => G (t,x)) 0 0 := by
    filter_upwards [base,tan,cj.eventually (by norm_num),
      ts.eventually (cf.eventually (by norm_num))] with x hx ht j f
    have dj : DifferentiableAt ℝ (fun y => J (x.1,y)) (F (0,x)) := by
      rw [hx]
      exact (j.differentiableAt (by norm_num)).comp x.2
        (f := fun y => (x.1,y)) (by fun_prop)
    have du : HasDerivAt (fun t : ℝ => (t,x)) ((1:ℝ),(0:ℝ × E)) 0 :=
      (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
    have d := (f.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 du
    have e := dj.hasFDerivAt.comp_hasDerivAt 0 d
    rw [hx,ht] at e
    exact e
  obtain ⟨C,cp,b⟩ := flat_step cg flat
  have is : Tendsto Prod.snd (𝓝 ((0:ℝ),a,(0:E))) (𝓝 (a,(0:E))) := continuousAt_snd
  refine ⟨C,cp,?_⟩
  filter_upwards [b,is.eventually base] with x h hx
  simpa only [G,hx,Prod.mk.eta] using h

end PlasmaLean.Circular
