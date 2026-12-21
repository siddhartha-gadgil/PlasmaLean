/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.FormFluxSurfaceEmbedded
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Local flattening of the embedded magnetic tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Forms

open Set Filter Topology Fields Vacuum

variable {R z : ℝ → ℝ → ℝ}

/-- Every small patch covers all nearby points of the surface, by openness
of the projection and the embedding of the compact quotient. -/
theorem EmbeddedTorus.patch (h : EmbeddedTorus R z) {p : ℝ × ℝ} {s : Set (ℝ × ℝ)}
    (hs : s ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 (torusMap R z p), y ∈ range (torusMap R z) → y ∈ torusMap R z '' s := by
  have hn := isOpenQuotientMap_torusProj.isOpenMap.image_mem_nhds hs
  rw [h.isClosedEmbedding_torusEmb.isInducing.nhds_eq_comap,
    h.periodicTorus.torusEmb_proj] at hn
  obtain ⟨t,nt,sub⟩ := mem_comap.mp hn
  filter_upwards [nt] with y hy
  rintro ⟨q,rfl⟩
  have a : torusProj q ∈ torusProj '' s :=
    sub (by rw [mem_preimage,h.periodicTorus.torusEmb_proj]; exact hy)
  obtain ⟨r,hr,e⟩ := a
  exact ⟨r,hr,by simpa only [h.periodicTorus.torusEmb_proj] using congrArg (torusEmb R z) e⟩

private theorem transverse (A : (ℝ × ℝ) →L[ℝ] Space) (inj : Function.Injective A) :
    ∃ (v : Space) (L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] Space),
      (L : ((ℝ × ℝ) × ℝ) →L[ℝ] Space) =
        A.comp (ContinuousLinearMap.fst ℝ _ _) + (ContinuousLinearMap.snd ℝ _ ℝ).smulRight v := by
  have dim : Module.finrank ℝ Space = 3 := by simp [Space]
  obtain ⟨v,hv⟩ : ∃ v, ∀ x, A x ≠ v := by
    by_contra! hs
    have le := LinearMap.finrank_le_finrank_of_surjective (f := A.toLinearMap) hs
    simp [dim,Module.finrank_prod] at le
  let D := A.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight v
  have hi : Function.Injective D.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x,t⟩ ht
    change A x + t • v = 0 at ht
    by_cases zt : t = 0
    · subst t
      simp only [zero_smul, add_zero] at ht
      rw [inj (ht.trans (map_zero A).symm)]
      rfl
    exfalso
    apply hv (t⁻¹ • (-x))
    rw [map_smul,map_neg,eq_neg_of_add_eq_zero_left ht,neg_neg,inv_smul_smul₀ zt]
  have de : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ Space := by
    simp [dim,Module.finrank_prod]
  exact ⟨v,(LinearEquiv.ofBijective D.toLinearMap
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank de).mp hi⟩).toContinuousLinearEquiv,rfl⟩

/-- In transverse coordinates the entire local surface is the zero slice. -/
theorem EmbeddedTorus.flatten (h : EmbeddedTorus R z) {x : Space} (hx : x ∈ range (torusMap R z)) :
    ∃ e : OpenPartialHomeomorph Space ((ℝ × ℝ) × ℝ), x ∈ e.source ∧
      (∀ y ∈ e.source, y ∈ range (torusMap R z) ↔ (e y).2 = 0) ∧
      ContDiffAt ℝ 2 e x ∧ ContDiffAt ℝ 2 e.symm (e x) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨v,L,hl⟩ := transverse _ (h.immersion p)
  let F := fun q : (ℝ × ℝ) × ℝ => torusMap R z q.1 + q.2 • v
  have zero (q) : F (q,0) = torusMap R z q := by simp [F]
  have smooth := h.toPeriodicC2Torus.contDiff_torusMap
  have cf : ContDiffAt ℝ 2 F (p,0) :=
    ((smooth.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)).contDiffAt
  have df : HasFDerivAt F (L : ((ℝ × ℝ) × ℝ) →L[ℝ] Space) (p,0) := by
    rw [hl]
    exact (((smooth.differentiable (by norm_num)) p).hasFDerivAt.comp (p,(0:ℝ))
      hasFDerivAt_fst).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (p,(0:ℝ)))).smul_const v)
  have strict := cf.hasStrictFDerivAt df (by norm_num)
  let d := strict.toOpenPartialHomeomorph F
  have mem : (p,0) ∈ d.source := strict.mem_toOpenPartialHomeomorph_source
  have inv : d.symm (torusMap R z p) = (p,0) := by
    rw [← zero]
    exact d.left_inv mem
  have target : torusMap R z p ∈ d.target := by
    rw [← zero]
    exact d.map_source mem
  let s := (fun q : ℝ × ℝ => (q,(0:ℝ))) ⁻¹' d.source
  have hs : s ∈ 𝓝 p := (d.open_source.preimage (continuous_id.prodMk continuous_const)).mem_nhds mem
  obtain ⟨U,hU,op,hp⟩ := mem_nhds_iff.mp (h.patch hs)
  refine ⟨d.symm.restrOpen U op,⟨target,hp⟩,?_,?_,?_⟩
  · intro y hy
    change y ∈ range (torusMap R z) ↔ (d.symm y).2 = 0
    constructor
    · intro hit
      obtain ⟨q,hq,rfl⟩ := hU hy.2 hit
      rw [← zero,show d.symm (F (q,0)) = (q,0) from d.left_inv hq]
    · intro eq
      refine ⟨(d.symm y).1,?_⟩
      rw [← zero,← eq]
      exact d.right_inv hy.1
  · change ContDiffAt ℝ 2 d.symm (torusMap R z p)
    rw [← zero]
    exact cf.to_localInverse df (by norm_num)
  · change ContDiffAt ℝ 2 F (d.symm (torusMap R z p))
    rwa [inv]

end PlasmaLean.Forms
