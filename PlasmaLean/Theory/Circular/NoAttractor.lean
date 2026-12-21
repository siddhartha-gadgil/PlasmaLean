/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Circular.Liouville
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # A positive invariant density precludes strict radial drift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.FlowVariation
open MeasureTheory Set Filter
open scoped Topology
private abbrev P := ℝ × ℝ

private theorem strict_test {K : Set P} (ck : IsCompact K) (nk : K ∈ 𝓝 (0:P))
    {F G : P → ℝ} (cf : ContinuousOn F K) (cg : ContinuousOn G K)
    (eq : (∫ z in K, F z) = ∫ z in K, G z)
    (le : ∀ z ∈ K, F z ≤ G z) (lt : ∀ᶠ z in 𝓝[≠] (0:P), F z < G z) :
    False := by
  have he := (integral_eq_iff_of_ae_le (cf.integrableOn_compact ck)
    (cg.integrableOn_compact ck) (ae_restrict_of_forall_mem ck.measurableSet le)).mp eq
  have hc : EqOn F G (interior K) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset interior_subset he)
      isOpen_interior (cf.mono interior_subset) (cg.mono interior_subset)
  obtain ⟨z,hz,hlt⟩ := ((eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr nk))).and lt).exists
  exact hlt.ne (hc hz)

private theorem test_invariant {K : Set P} (ck : IsCompact K) (nk : K ∈ 𝓝 (0:P))
    {R : P → P} {E d : P → ℝ} (inj : InjOn R K) (onto : R '' K ∈ 𝓝 (0:P))
    (ce : Continuous E) (pos : ∀ z ∈ K ∪ R '' K, z ≠ 0 → 0 < E z)
    (dp : ∀ z ∈ K ∪ R '' K, 0 < d z)
    (jac : ∀ z ∈ K, DifferentiableAt ℝ R z ∧ d (R z) * (fderiv ℝ R z).det = d z) :
    ∃ m : ℝ, 0 < m ∧ (∫ z in K, max (m - E z) 0 * d z) =
      ∫ z in K, max (m - E (R z)) 0 * d z := by
  let : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) := Measure.prod.instIsAddHaarMeasure _ _
  have cr : ContinuousOn R K := fun z hz => (jac z hz).1.continuousAt.continuousWithinAt
  have cu := ck.union (ck.image_of_continuousOn cr)
  have hz : (0:P) ∈ interior (K ∩ R '' K) := mem_interior_iff_mem_nhds.mpr (inter_mem nk onto)
  obtain ⟨m,hm,h⟩ := (cu.diff isOpen_interior).exists_forall_le'
    (ce.continuousOn (s := (K ∪ R '' K) \ interior (K ∩ R '' K)))
    (fun z h => pos z h.1 (by rintro rfl; exact h.2 hz))
  let F := fun z => max (m - E z) 0 * d z
  have common (S : Set P) (h₁ : S ⊆ K ∪ R '' K) (h₂ : K ∩ R '' K ⊆ S) :
      (∫ z in K ∪ R '' K, F z) = ∫ z in S, F z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero cu.measurableSet h₁ ?_
    intro z hz
    have hle := h z ⟨hz.1,fun h' => hz.2 (h₂ (interior_subset h'))⟩
    simp [F,max_eq_right (sub_nonpos.mpr hle)]
  refine ⟨m,hm,?_⟩
  change (∫ z in K, F z) = _
  rw [← common K subset_union_left inter_subset_left,
    common _ subset_union_right inter_subset_right,
    integral_image_eq_integral_abs_det_fderiv_smul volume ck.measurableSet
      (f' := fderiv ℝ R) (fun z hz => (jac z hz).1.hasFDerivAt.hasFDerivWithinAt) inj]
  apply setIntegral_congr_fun ck.measurableSet
  intro z hz
  have hj := (jac z hz).2
  have hdet : 0 < (fderiv ℝ R z).det :=
    pos_of_mul_pos_right (hj.symm ▸ dp z (Or.inl hz)) (dp _ (Or.inr ⟨z,hz,rfl⟩)).le
  simp only [F,smul_eq_mul,abs_of_pos hdet]
  rw [mul_comm,mul_assoc,hj]

private theorem test_strict {K : Set P} (ck : IsCompact K) (nk : K ∈ 𝓝 (0:P))
    {E F d : P → ℝ} (ce : ContinuousOn E K) (cf : ContinuousOn F K) (cd : ContinuousOn d K)
    (dp : ∀ z ∈ K, 0 < d z) (e0 : E 0 = 0) (f0 : F 0 = 0)
    {m : ℝ} (hm : 0 < m)
    (eq : (∫ z in K, max (m - E z) 0 * d z) = ∫ z in K, max (m - F z) 0 * d z)
    (drift : ∀ z ∈ K, z ≠ 0 → E z < F z) : False := by
  refine strict_test ck nk (((continuousOn_const.sub cf).sup continuousOn_const).mul cd)
    (((continuousOn_const.sub ce).sup continuousOn_const).mul cd) eq.symm ?_ ?_
  · intro z hz
    have he : E z ≤ F z := by
      rcases eq_or_ne z 0 with rfl|hn
      · rw [e0,f0]
      · exact (drift z hz hn).le
    exact mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_left he m) le_rfl) (dp z hz).le
  · rw [eventually_nhdsWithin_iff]
    have ev : ∀ᶠ z in 𝓝 (0:P), F z < m :=
      (cf.continuousAt nk).eventually (gt_mem_nhds (by simpa [f0] using hm))
    filter_upwards [ev,nk] with z hz hk hn
    have he := drift z hk hn
    simp only [Pi.mul_apply,Pi.sub_apply]
    rw [max_eq_left (sub_nonneg.mpr hz.le),max_eq_left (sub_nonneg.mpr (he.trans hz).le)]
    exact mul_lt_mul_of_pos_right (sub_lt_sub_left he m) (dp z hk)

/-- A locally injective map preserving positive density and covering a
neighborhood of its fixed point cannot strictly raise or strictly lower a
continuous energy with a strict minimum there. -/
theorem no_attractor {R : ℝ × ℝ → ℝ × ℝ} {d E : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (r0 : R 0 = 0) (u : U ∈ 𝓝 0) (inj : Set.InjOn R U)
    (onto : 𝓝 0 ≤ Filter.map R (𝓝 0)) (cd : ContinuousOn d U) (d0 : 0 < d 0)
    (jac : ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ R z ∧ d (R z) * (fderiv ℝ R z).det = d z)
    (ce : Continuous E) (e0 : E 0 = 0) (pos : ∀ᶠ z in 𝓝[≠] 0, 0 < E z) :
    ¬ (∀ᶠ z in 𝓝[≠] 0, E (R z) < E z) ∧ ¬ (∀ᶠ z in 𝓝[≠] 0, E z < E (R z)) := by
  rw [← not_or]
  intro drift
  have hV : ∃ V ∈ 𝓝 (0:P), (∀ z ∈ V, z ≠ 0 → E (R z) < E z) ∨
      (∀ z ∈ V, z ≠ 0 → E z < E (R z)) := by
    rcases drift with h|h
    · rw [eventually_nhdsWithin_iff] at h
      exact ⟨_,h,Or.inl fun _ hz => hz⟩
    · rw [eventually_nhdsWithin_iff] at h
      exact ⟨_,h,Or.inr fun _ hz => hz⟩
  obtain ⟨V,nv,hv⟩ := hV
  rw [eventually_nhdsWithin_iff] at pos
  have dp : ∀ᶠ z in 𝓝 0, 0 < d z := (cd.continuousAt u).eventually (lt_mem_nhds d0)
  have cr : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa only [r0] using jac.self_of_nhds.1.continuousAt.tendsto
  have nb := inter_mem (inter_mem u nv) (inter_mem jac (inter_mem (pos.and dp)
    (cr.eventually (pos.and dp))))
  obtain ⟨K,ck,nki,hki⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr nb)
  have nk := mem_interior_iff_mem_nhds.mp nki
  have hk := hki.trans interior_subset
  have all (z) (hz : z ∈ K ∪ R '' K) : (z ≠ 0 → 0 < E z) ∧ 0 < d z := by
    rcases hz with hz|⟨x,hx,rfl⟩
    · exact (hk hz).2.2.1
    · exact (hk hx).2.2.2
  have sub : K ⊆ U := fun _ hz => (hk hz).1.1
  have j (z) (hz : z ∈ K) := (hk hz).2.1
  obtain ⟨m,hm,he⟩ := test_invariant ck nk (inj.mono sub) (onto (image_mem_map nk))
    ce (fun z hz => (all z hz).1) (fun z hz => (all z hz).2) j
  have c : ContinuousOn (fun z => E (R z)) K := fun z hz =>
    (ce.continuousAt.comp (j z hz).1.continuousAt).continuousWithinAt
  have pd (z) (hz : z ∈ K) := (all z (Or.inl hz)).2
  rcases hv with h|h
  · exact test_strict ck nk c ce.continuousOn (cd.mono sub) pd (by simp [r0,e0]) e0 hm he.symm
      (fun z hz => h z (hk hz).1.2)
  · exact test_strict ck nk ce.continuousOn c (cd.mono sub) pd e0 (by simp [r0,e0]) hm he
      (fun z hz => h z (hk hz).1.2)

end PlasmaLean.Circular.FlowVariation
