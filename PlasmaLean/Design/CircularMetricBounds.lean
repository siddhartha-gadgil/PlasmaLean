/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPressureAE

/-! # Uniform ellipticity and Lipschitz bounds for the pressure metric -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology


open Fields Forms Contract
open scoped RealInnerProductSpace

private def metricCell := Icc (0:ℝ) (2*π) ×ˢ Icc (0:ℝ) (2*π)

private theorem reduce_metric_cell {E : Type*} {f : ℝ × ℝ → E}
    (px : ∀ x t, f (x+2*π,t) = f (x,t)) (pt : ∀ x t, f (x,t+2*π) = f (x,t))
    (q : ℝ × ℝ) : ∃ y ∈ metricCell, f y = f q := by
  obtain ⟨x,t⟩ := q
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos t 0
  rw [zero_add] at hn hk
  have ex : Function.Periodic (fun x => f (x,t-k • (2*π))) (2*π) := fun _ => px _ _
  have et : Function.Periodic (fun t => f (x,t)) (2*π) := pt x
  exact ⟨(x-n • (2*π),t-k • (2*π)),⟨Ico_subset_Icc_self hn,Ico_subset_Icc_self hk⟩,
    (ex.sub_zsmul_eq (x := x) n).trans (et.sub_zsmul_eq (x := t) k)⟩

theorem periodic_diff_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (cf : ContDiff ℝ 1 f)
    (px : ∀ x t, f (x+2*π,t) = f (x,t)) (pt : ∀ x t, f (x,t+2*π) = f (x,t)) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, ‖f x‖ ≤ C) ∧ ∀ x y, ‖f x - f y‖ ≤ C*‖x-y‖ := by
  have cp : IsCompact metricCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn cf.continuous.continuousOn
  obtain ⟨N,d⟩ := cp.exists_bound_of_continuousOn
    (cf.continuous_fderiv (by norm_num)).continuousOn
  let C := |M| + |N| + 1
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C,pc,?_,?_⟩
  · intro x
    obtain ⟨y,hy,e⟩ := reduce_metric_cell px pt x
    rw [← e]
    exact (b _ hy).trans (by unfold C; linarith [le_abs_self M,abs_nonneg N])
  have shift (a : ℝ × ℝ) (h : ∀ q, f (q+a) = f q) (q : ℝ × ℝ) :
      fderiv ℝ f (q+a) = fderiv ℝ f q := by
    rw [← fderiv_comp_add_right,funext h]
  have lip : LipschitzWith ⟨C,pc.le⟩ f := by
    apply lipschitzWith_of_nnNorm_fderiv_le (cf.differentiable (by norm_num))
    intro x
    obtain ⟨y,hy,e⟩ := reduce_metric_cell (f := fderiv ℝ f)
      (fun u v => by simpa using shift (2*π,0) (by rintro ⟨a,b⟩; simp [px]) (u,v))
      (fun u v => by simpa using shift (0,2*π) (by rintro ⟨a,b⟩; simp [pt]) (u,v)) x
    rw [← e]
    change ‖fderiv ℝ f y‖ ≤ C
    exact (d _ hy).trans (by unfold C; linarith [le_abs_self N,abs_nonneg M])
  intro x y
  have e : dist (f x) (f y) ≤ C * dist x y := lip.dist_le_mul x y
  simpa only [dist_eq_norm] using e

private theorem metric_lower {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space}
    (ca : Continuous A) (px : ∀ x t, A (x+2*π,t) = A (x,t))
    (pt : ∀ x t, A (x,t+2*π) = A (x,t)) (nz : ∀ q v, v ≠ 0 → A q v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ q v, c*‖v‖ ≤ ‖A q v‖ := by
  let S := Metric.sphere (0 : ℝ × ℝ) 1
  have ne : S.Nonempty := ⟨(1,0),by simp [S,Prod.norm_def]⟩
  have cp : IsCompact metricCell := isCompact_Icc.prod isCompact_Icc
  have cell : metricCell.Nonempty :=
    ⟨(0,0),left_mem_Icc.mpr two_pi_pos.le,left_mem_Icc.mpr two_pi_pos.le⟩
  let g := fun x : (ℝ × ℝ) × (ℝ × ℝ) => ‖A x.1 x.2‖
  have cg : Continuous g := ((ca.comp continuous_fst).clm_apply continuous_snd).norm
  obtain ⟨w,hw,low⟩ := (cp.prod (isCompact_sphere (0 : ℝ × ℝ) 1)).exists_isMinOn
    (cell.prod ne) cg.continuousOn
  have nw : ‖w.2‖ = 1 := by
    have m : w.2 ∈ S := hw.2
    simpa [S,Metric.mem_sphere] using m
  have pw : 0 < g w := norm_pos_iff.mpr (nz w.1 w.2 (norm_ne_zero_iff.mp (by rw [nw]; norm_num)))
  refine ⟨g w,pw,?_⟩
  intro q v
  by_cases hv : v = 0
  · rw [hv,norm_zero,mul_zero]; exact norm_nonneg _
  obtain ⟨y,hy,e⟩ := reduce_metric_cell px pt q
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ S := by
    rw [show S = Metric.sphere (0 : ℝ × ℝ) 1 by rfl,Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  have b : g w ≤ g (y,u) := low (show (y,u) ∈ metricCell ×ˢ S from ⟨hy,hu⟩)
  change g w ≤ ‖A y u‖ at b
  rw [e] at b
  have eu : ‖v‖ • u = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _
  conv => rhs; rw [← eu,map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

private theorem weight_dist (x y s : ℝ) (hs : 0 ≤ s) :
    |√(x^2+s) - √(y^2+s)| ≤ |x-y| := by
  have b (a b : ℝ) : √(a^2+s) - √(b^2+s) ≤ |a-b| := by
    rw [sub_le_iff_le_add]
    apply Real.sqrt_le_iff.mpr
    have hb : |b| ≤ √(b^2+s) :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr (by rw [sq_abs]; linarith)
    have d : (a-b)*b ≤ |a-b| * √(b^2+s) := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    refine ⟨by positivity,?_⟩
    rw [add_sq,sq_abs,Real.sq_sqrt (by positivity)]
    nlinarith
  rw [abs_le]
  exact ⟨by rw [neg_le,neg_sub,abs_sub_comm]; exact b y x,b x y⟩

theorem pressure_metric_bounds_on (T : ℝ) (pT : 0 ≤ T) {R z : ℝ → ℝ → ℝ} {B : ℝ × ℝ → Space} {m : ℝ}
    (emb : EmbeddedTorus R z) (b : TraceForm (torusMap R z) B 1 m) (nz : ∀ q, B q ≠ 0) :
    let K := torusMap R z
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Set.Icc (0:ℝ) T,
      let A := pressureMetric K B t
      (∀ q v, c*‖v‖ ≤ ‖A q v‖ ∧ ‖A q v‖ ≤ C*‖v‖) ∧
      ∀ x y, ‖A x - A y‖ ≤ C*‖x-y‖ := by
  intro K
  have cb : ContDiff ℝ 1 B := by simpa using b.1
  obtain ⟨M,pm,bm,lm⟩ := periodic_diff_bounds cb b.2.1 b.2.2.1
  let D := fderiv ℝ K
  have cd : ContDiff ℝ 1 D := emb.contDiff_torusMap.fderiv_right (by norm_num)
  have shift (a : ℝ × ℝ) (h : ∀ q, K (q+a) = K q) (q : ℝ × ℝ) :
      D (q+a) = D q := by
    unfold D
    rw [← fderiv_comp_add_right,funext h]
  obtain ⟨N,pn,bn,ln⟩ := periodic_diff_bounds cd
    (fun x y => by simpa using shift (2*π,0) emb.torusMap_add_θ (x,y))
    (fun x y => by simpa using shift (0,2*π) emb.torusMap_add_φ (x,y))
  obtain ⟨ca,px,pt,_⟩ := pressureMetric_regular emb b (le_refl (0:ℝ))
  have na (q v : ℝ × ℝ) (hv : v ≠ 0) : pressureMetric K B 0 q v ≠ 0 := by
    have nd : D q v ≠ 0 := fun e => hv (emb.immersion q (e.trans (map_zero (D q)).symm))
    simpa [pressureMetric,Real.sqrt_sq (norm_nonneg _)] using
      smul_ne_zero (norm_ne_zero_iff.mpr (nz q)) nd
  obtain ⟨c,pc,lc⟩ := metric_lower ca px pt na
  let C := (M+T+2)*N+M*N
  refine ⟨c,C,pc,by unfold C; positivity,?_⟩
  intro t ht A
  let w := fun x => √(‖B x‖^2+2*t)
  have h0 := ht.1
  have low (x) : ‖B x‖ ≤ w x :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by linarith)
  have top (x) : ‖w x‖ ≤ M+T+2 := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith [bm x,ht.2,norm_nonneg (B x),mul_nonneg pm.le pT]⟩
  have lip (x y) : ‖w x - w y‖ ≤ M * ‖x-y‖ := by
    rw [Real.norm_eq_abs]
    exact (weight_dist _ _ _ (by positivity)).trans
      ((abs_norm_sub_norm_le _ _).trans (lm x y))
  constructor
  · intro q v
    constructor
    · apply (lc q v).trans
      change ‖pressureMetric K B 0 q v‖ ≤ ‖w q • D q v‖
      simp only [pressureMetric,smul_apply,mul_zero,add_zero,Real.sqrt_sq (norm_nonneg _),
        norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      rw [Real.norm_of_nonneg (show 0 ≤ w q from Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (low q) (norm_nonneg _)
    · apply ((A q).le_opNorm v).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      change ‖w q • D q‖ ≤ C
      rw [norm_smul]
      exact (mul_le_mul (top q) (bn q) (norm_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
  intro x y
  have e : A x - A y = w x • (D x - D y) + (w x-w y) • D y := by
    change w x • D x - w y • D y = _
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply,add_apply,smul_apply,smul_sub,sub_smul]
    abel
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  calc
    _ ≤ (M+T+2)*(N*‖x-y‖) + (M*‖x-y‖)*N :=
      add_le_add (mul_le_mul (top x) (ln x y) (norm_nonneg _) (by positivity))
        (mul_le_mul (lip x y) (bn y) (norm_nonneg _) (by positivity))
    _ = C*‖x-y‖ := by unfold C; ring

theorem pressure_metric_bounds {R z : ℝ → ℝ → ℝ} {B : ℝ × ℝ → Space} {m : ℝ}
    (emb : EmbeddedTorus R z) (b : TraceForm (torusMap R z) B 1 m) (nz : ∀ q, B q ≠ 0) :
    let K := torusMap R z
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      let A := pressureMetric K B t
      (∀ q v, c*‖v‖ ≤ ‖A q v‖ ∧ ‖A q v‖ ≤ C*‖v‖) ∧
      ∀ x y, ‖A x - A y‖ ≤ C*‖x-y‖ := by
  exact pressure_metric_bounds_on 1 zero_le_one emb b nz

end PlasmaLean.Circular.Construction.Flow
