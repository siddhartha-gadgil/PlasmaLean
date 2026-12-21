/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAnchorSource

/-! # Critical anchors approach the whole angular cover -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {m l : ℝ} {S : Set (ℝ × ℝ)}


private theorem patch_turn {r x a : ℝ} (pr : 0 < r) (_rp : r ≤ π)
    (h : cos r < cos (x-a)) :
    ∃ n : ℤ, |x+n • (2*π)-a| < r := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos (x-a) (-π)
  let u := x-a-n • (2*π)
  have b : |u| ≤ π := abs_le.mpr ⟨hn.1,by unfold u; linarith [hn.2]⟩
  have e : cos |u| = cos (x-a) := by rw [cos_abs]; exact cos_periodic.sub_zsmul_eq n
  refine ⟨-n,?_⟩
  rw [neg_smul,show x+ -(n • (2*π))-a = u by unfold u; abel]
  exact lt_of_not_ge fun ge => h.not_ge (e.symm.le.trans
    (cos_le_cos_of_nonneg_of_le_pi pr.le b ge))

variable {p : Poly} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem IrrationalTorus.anchor_patch (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    (q : ℝ × ℝ) {ε : ℝ} (pe : 0 < ε) :
    let K := torusMap R z
    let B := target p ∘ K
    ∀ᶠ t : ℝ in 𝓝[>] 0, let A := pressureMetric K B t
      ∃ y, CriticalAnchor A (criticalPeriod A) y ∧ dist y q < ε := by
  intro K B
  let r := min ε π
  have pr := lt_min pe pi_pos
  have rp : r ≤ π := min_le_right _ _
  let f := fun x : ℝ => expNegInvGlue (cos x-cos r)
  have cf : ContDiff ℝ 5 f :=
    (expNegInvGlue.contDiff (n := 5)).comp (contDiff_cos.sub contDiff_const)
  have pf : 0 < f 0 := expNegInvGlue.pos_of_pos (sub_pos.mpr
    (cos_lt_cos_of_nonneg_of_le_pi le_rfl rp pr))
  let g := fun y : ℝ × ℝ => f (y.1-q.1)*f (y.2-q.2)
  have cg : ContDiff ℝ 5 g := (cf.comp (contDiff_fst.sub contDiff_const)).mul
    (cf.comp (contDiff_snd.sub contDiff_const))
  have gx : ∀ x u, g (x+2*π,u) = g (x,u) := by
    intro x u
    simp [g,f,add_sub_right_comm x]
  have gt : ∀ x u, g (x,u+2*π) = g (x,u) := by
    intro x u
    simp [g,f,add_sub_right_comm u]
  have nn (x) : 0 ≤ f x := expNegInvGlue.nonneg _
  have pos : 0 < g q := by simpa [g] using mul_pos pf pf
  filter_upwards [h.anchor_source hh cg gx gt (fun _ => mul_nonneg (nn _) (nn _)) pos,
    self_mem_nhdsWithin] with t ht tp
  intro A
  obtain ⟨y,hy,py⟩ := ht
  have turn (x a : ℝ) (e : 0 < f (x-a)) : ∃ n : ℤ, |x+n • (2*π)-a| < r := by
    apply patch_turn pr rp
    by_contra! le
    exact e.ne' (expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr le))
  obtain ⟨k,hk⟩ := turn y.1 q.1 (pos_of_mul_pos_left py (nn _))
  obtain ⟨n,hn⟩ := turn y.2 q.2 (pos_of_mul_pos_right py (nn _))
  obtain ⟨_,px,pt,_⟩ := pressureMetric_regular h.2.2.2.2.1 (h.seed_form hh) (show 0 < t from tp).le
  refine ⟨_,hy.grid px pt k n,?_⟩
  rw [dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (max_lt hk hn).trans_le (min_le_left _ _)

/-- For any resolution a single jump threshold works simultaneously for every
angular point. No claim of density at a fixed positive jump is made. -/
theorem IrrationalTorus.anchor_net (h : IrrationalTorus p R z ι) (hh : IsHarmonic p)
    {ε : ℝ} (pe : 0 < ε) :
    let K := torusMap R z
    let B := target p ∘ K
    ∀ᶠ t : ℝ in 𝓝[>] 0, let A := pressureMetric K B t
      ∀ q, ∃ y, CriticalAnchor A (criticalPeriod A) y ∧ dist y q < ε := by
  intro K B
  have cp := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 2*π))
  obtain ⟨s,cov⟩ := cp.elim_finite_subcover (fun x => Metric.ball x (ε/2))
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos pe)⟩)
  let P := fun x (t : ℝ) => ∃ y, CriticalAnchor (pressureMetric K B t)
    (criticalPeriod (pressureMetric K B t)) y ∧ dist y x < ε/2
  have all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ s, P x t :=
    (eventually_all_finset s).mpr (fun x _ => h.anchor_patch hh x (half_pos pe))
  filter_upwards [all,self_mem_nhdsWithin] with t ht tp
  intro A q
  obtain ⟨_,px,pt,_⟩ := pressureMetric_regular h.2.2.2.2.1 (h.seed_form hh) (show 0 < t from tp).le
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  rw [zero_add] at hk hn
  let v := (k • (2*π),n • (2*π))
  obtain ⟨x,hx,near⟩ := mem_iUnion₂.mp (cov (a := q-v)
    ⟨Ico_subset_Icc_self hk,Ico_subset_Icc_self hn⟩)
  obtain ⟨y,hy,d⟩ := ht x hx
  refine ⟨_,hy.grid px pt k n,?_⟩
  change dist (q-v) x < ε/2 at near
  change dist (y+v) q < ε
  have e : dist (y+v) q = dist y (q-v) := by rw [← dist_add_right y (q-v) v,sub_add_cancel]
  rw [e]
  linarith [dist_triangle_right y (q-v) x]

end PlasmaLean.Circular.Construction.Flow
