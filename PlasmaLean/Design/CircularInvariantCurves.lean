/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTranslatedGraph

/-! # Small invariant section regions from the translated-graph problem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {A B τ : ℝ}

private theorem small_graphs (hA : 0 < A) (hB : 0 < B) (hab : A*B = 2)
    (e : OpenPartialHomeomorph Plane Plane) (src : (0:Plane) ∈ e.source) (h0 : e 0 = 0)
    {U : Set Plane} (hu : U ∈ 𝓝 0) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2*π) →
      (∀ α, f α ∈ Icc 1 5) → ∃ L ⊆ U, SectionRegion L ∧
      frontier L = Set.range (fun α => e.symm (s • polarPoint A B (α,f α))) := by
  have tgt : (0:Plane) ∈ e.target := h0 ▸ e.map_source src
  have iz : e.symm 0 = 0 := by simpa only [h0] using e.left_inv src
  have c : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [iz] using (e.continuousAt_symm tgt).tendsto
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds tgt) (c hu))
  let M := 3*(A+B)
  have hm : 0 < M := by unfold M; positivity
  have sm : ∀ᶠ s : ℝ in 𝓝 0, ‖s‖*M < δ :=
    (continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hδ))
  filter_upwards [sm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hn
  change s ≠ 0 at hn
  intro f cf per bounds
  obtain ⟨K,hk,fr⟩ := polar_graph hA hB hab zero_lt_one cf per bounds
  have b : K ⊆ Metric.closedBall 0 M := by
    apply region_bound hk hm
    rw [fr]
    rintro _ ⟨α,rfl⟩
    have le : √(f α) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [(bounds α).2]⟩
    change ‖√(f α) • ellipse A B α‖ ≤ M
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul le _ (norm_nonneg _) (by norm_num)
    simp only [ellipse,ellipseX,ellipseY,Prod.norm_def,Real.norm_eq_abs,abs_mul,abs_neg,
      abs_of_pos hA,abs_of_pos hB,max_le_iff]
    constructor <;> nlinarith [abs_cos_le_one α,abs_sin_le_one α]
  let d : OpenPartialHomeomorph Plane Plane :=
    (Homeomorph.smulOfNeZero s hn : Plane ≃ₜ Plane).toOpenPartialHomeomorph
  have ds : K ⊆ d.source := subset_univ K
  have hd := hk.image d ds (smul_zero s)
  have sd : d '' K ⊆ e.target ∩ e.symm ⁻¹' U := by
    rintro _ ⟨x,hx,rfl⟩
    apply sub
    have le := b hx
    rw [Metric.mem_closedBall,dist_zero_right] at le
    change s • x ∈ Metric.ball (0:Plane) δ
    rw [Metric.mem_ball,dist_zero_right,norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (norm_nonneg _)) hs
  have de : d '' K ⊆ e.symm.source := sd.trans inter_subset_left
  refine ⟨_,?_,hd.image e.symm de iz,?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact (sd hx).2
  · rw [hd.frontier_image e.symm de,hk.frontier_image d ds,fr,← Set.range_comp,← Set.range_comp]
    rfl

theorem MagneticTwist.invariant_boundaries {g : Flow p (2*π)} (h : g.MagneticTwist A B τ)
    (hh : IsHarmonic p) (hp : Seed.Fits p) (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (graph : TranslatedGraph τ) :
    ∀ U ∈ 𝓝 (0:Plane), ∃ K ⊆ U, SectionRegion K ∧ g.returnMap '' frontier K = frontier K := by
  intro U hu
  obtain ⟨n,ε,he,solve⟩ := graph
  obtain ⟨e,E,src,h0,all⟩ := h.small_twist hh hp hA hB ha hb hd zero_lt_one 5
  have small := small_graphs hA hB (axes_product hA hB ha hb hd) e src h0 hu
  obtain ⟨s,⟨solver,hs⟩,sm,rep,hit⟩ := ((solve.and small).and (all n ε he)).exists
  obtain ⟨f,c,cf,per,bounds,eq⟩ := solver (E s) sm
  obtain ⟨K,sub,hk,fr⟩ := hs f cf per bounds
  exact ⟨K,sub,hk,by rw [fr]; exact rep.invariant sm hit cf per bounds eq⟩

end PlasmaLean.Circular.Construction.Flow
