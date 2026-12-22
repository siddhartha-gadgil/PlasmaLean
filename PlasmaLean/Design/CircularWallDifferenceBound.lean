/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBulkShellEndpoints

/-! # Uniform radial bound for the pressure difference in a collar -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open Filter Topology Metric

open scoped ComplexConjugate

open MeasureTheory


theorem CurvedFace.difference_bound (i : CurvedFace) {t : ℝ} (b : i.Balanced t) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
      ContinuousOn (fun p : BoxPoint => i.difference t p.2 p.1 * i.factorAt p)
        (Icc (-δ) δ ×ˢ angularCell) ∧
      ∀ q ∈ angularCell, ∀ r ∈ Icc (-δ) δ,
        ‖i.difference t q r * i.factorAt (r,q)‖ ≤ M * |r| := by
  obtain ⟨U,V,vx,vy,bal⟩ := b
  have ct := i.tube_analytic i.normal_analytic
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have sub : ({0} : Set ℝ) ×ˢ angularCell ⊆ i.tube ⁻¹' (U ∩ V) := by
    rintro ⟨r,q⟩ ⟨hr,_⟩
    change r = 0 at hr
    subst r
    simpa [tube,ray] using And.intro (bal q).1 (bal q).2.1
  obtain ⟨u,v,ou,_,hu,hv,inc⟩ := generalized_tube_lemma isCompact_singleton cp
    ((vx.isOpen.inter vy.isOpen).preimage ct.continuous) sub
  obtain ⟨d,pd,hd⟩ := nhds_basis_closedBall.mem_iff.mp (ou.mem_nhds (hu (mem_singleton _)))
  rw [Real.closedBall_eq_Icc,zero_sub,zero_add] at hd
  let S := Icc (-d) d ×ˢ angularCell
  let F := fun p : BoxPoint => i.difference t p.2 p.1
  have sm (p) (hp : p ∈ S) : ContDiffAt ℝ 1 F p := by
    have mem : i.tube p ∈ U ∩ V := inc ⟨hd hp.1,hv hp.2⟩
    have c : ContDiffAt ℝ 1 i.tube p := (ct p trivial).contDiffAt
    have a : ContDiffAt ℝ 1 (i.X ∘ i.tube) p := (vx.analyticOnNhd _ mem.1).contDiffAt.comp p c
    have b : ContDiffAt ℝ 1 (i.Y ∘ i.tube) p := (vy.analyticOnNhd _ mem.2).contDiffAt.comp p c
    exact (((b.norm_sq (𝕜 := ℝ)).div_const 2).sub ((a.norm_sq (𝕜 := ℝ)).div_const 2)).sub contDiffAt_const
  have cf : ContinuousOn F S := fun p hp => (sm p hp).continuousAt.continuousWithinAt
  have df : ContinuousOn (fderiv ℝ F) S := fun p hp =>
    ((sm p hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have cs : IsCompact S := isCompact_Icc.prod cp
  obtain ⟨A,ha⟩ := cs.exists_bound_of_continuousOn df
  obtain ⟨B,hb⟩ := cs.exists_bound_of_continuousOn i.factor_cont.continuousOn
  refine ⟨d,max 1 (A*B),pd,lt_of_lt_of_le one_pos (le_max_left _ _),
    cf.mul i.factor_cont.continuousOn,?_⟩
  intro q hq r hr
  have cv : Convex ℝ S := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have lip := cv.norm_image_sub_le_of_norm_fderiv_le
    (fun p hp => (sm p hp).differentiableAt one_ne_zero) ha
    (show ((0:ℝ),q) ∈ S from ⟨⟨neg_nonpos.mpr pd.le,pd.le⟩,hq⟩)
    (show (r,q) ∈ S from ⟨hr,hq⟩)
  have eq : F (0,q) = 0 := by
    simp only [F,difference,ray,zero_smul,add_zero]
    linarith [(bal q).2.2]
  rw [eq,sub_zero,Prod.norm_def] at lip
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,max_eq_left (abs_nonneg r),
    Real.norm_eq_abs] at lip
  rw [norm_mul]
  calc
    _ ≤ A * |r| * B := mul_le_mul (by simpa [F] using lip) (hb (r,q) ⟨hr,hq⟩)
      (norm_nonneg _) ((abs_nonneg _).trans lip)
    _ = A * B * |r| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end PlasmaLean.Circular.Construction.Flow.Persist
