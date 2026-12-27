/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumInterior

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal ENNReal RealInnerProductSpace
namespace TimeFiber
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] [IsSeparable μ]

abbrev Fiber (p : ℝ≥0∞) := Lp ℝ p μ
abbrev Global (p : ℝ≥0∞) := Lp ℝ p ((volume : Measure ℝ).prod μ)
abbrev Bundle (p : ℝ≥0∞) [Fact (1 ≤ p)] := Lp (Fiber μ p) p (volume : Measure ℝ)

variable {μ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem nz (p : ℝ≥0∞) [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

theorem strong {E : Type} [MetricSpace E] [SecondCountableTopology E] {f : ℝ → E}
    (h : ∀ c, Measurable (fun x => dist (f x) c)) : StronglyMeasurable f := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose r pr ir using fun x : s => Metric.isOpen_iff.mp hs x.val x.property
  let u (x : s) := Metric.ball x.val (r x)
  obtain ⟨t,ct,et⟩ := TopologicalSpace.isOpen_iUnion_countable u (fun _ => Metric.isOpen_ball)
  have eq : s = ⋃ i, u i := by
    exact Subset.antisymm (fun x a => mem_iUnion.mpr ⟨⟨x,a⟩,Metric.mem_ball_self (pr _)⟩)
      (iUnion_subset ir)
  rw [eq,← et,preimage_iUnion₂]
  exact MeasurableSet.biUnion ct (fun i _ => measurableSet_lt (h i.val) measurable_const)

omit [Fact (1 ≤ p)] in
omit [IsSeparable μ] in
theorem slice_meas (p : ℝ≥0∞) (pn : p ≠ 0) (hp : p ≠ ∞)
    (f : ℝ × Ω → ℝ) (m : Measurable f) :
    Measurable (fun x : ℝ => eLpNorm (fun y => f (x,y)) p μ) := by
  have a : Measurable (fun z => ‖f z‖ₑ ^ p.toReal) := by fun_prop
  have b := a.lintegral_prod_right' (ν := μ)
  have e (x : ℝ) : eLpNorm (fun y => f (x,y)) p μ =
      (∫⁻ y, ‖f (x,y)‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal pn hp
      ((m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  simp_rw [e]
  exact b.pow_const _

def slice (u : Global μ p) (x : ℝ) : Fiber μ p := by
  classical
  exact if a : MemLp (fun y => u (x,y)) p μ then a.toLp _ else 0

theorem slice_strong (hp : p ≠ ∞) (u : Global μ p) : StronglyMeasurable (slice u) := by
  classical
  have : Fact (p ≠ ∞) := ⟨hp⟩
  apply strong
  intro v
  have m := (Lp.stronglyMeasurable u).measurable
  have a : MeasurableSet {x : ℝ | MemLp (fun y => u (x,y)) p μ} := by
    simp only [MemLp,inhmgELpNorm_eq_eLpNorm (Fact.out : 1 ≤ p)]
    exact measurableSet_lt (slice_meas (μ:=μ) p (nz p) hp u m) measurable_const
  have b := slice_meas (μ:=μ) p (nz p) hp (fun z => u z - v z.2)
    (m.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))
  let s := {x : ℝ | MemLp (fun y => u (x,y)) p μ}
  let dec : DecidablePred (fun x => x ∈ s) := fun _ => Classical.propDecidable _
  have d := @Measurable.piecewise _ _ s _ _ _ _ dec a b.ennreal_toReal
    (measurable_const (a := dist (0 : Fiber μ p) v))
  refine Eq.mp (congrArg Measurable (funext ?_)) d
  intro x
  by_cases h : MemLp (fun y => u (x,y)) p μ
  · rw [piecewise_eq_of_mem s _ _ (show x ∈ s from h),slice,dite_eq_left h,dist_edist,Lp.edist_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (h.coeFn_toLp.symm.sub EventuallyEq.rfl))
  · rw [piecewise_eq_of_notMem s _ _ (show x ∉ s from h),slice,dite_eq_right h]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
include hp

omit [IsSeparable μ] in
theorem slice_ae (u : Global μ p) :
    ∀ᵐ x : ℝ, ⇑(slice u x) =ᵐ[μ] fun y => u (x,y) := by
  have m := (Lp.stronglyMeasurable u).measurable
  have a : Measurable (fun z => ‖u z‖ₑ ^ p.toReal) := by fun_prop
  have b := (memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp
    (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  rw [lintegral_prod _ a.aemeasurable] at b
  filter_upwards [ae_lt_top a.lintegral_prod_right' b.ne] with x r
  have h : MemLp (fun y => u (x,y)) p μ :=
    (memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp
      (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr r
  rw [slice,dite_eq_left h]
  exact h.coeFn_toLp

theorem slice_norm (u : Global μ p) :
    eLpNorm (slice u) p volume = eLpNorm u p (volume.prod μ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) hp (slice_strong hp u).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) hp (Lp.aestronglyMeasurable u),
    lintegral_prod _ (by have := (Lp.stronglyMeasurable u).measurable; fun_prop)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [slice_ae hp u] with x e
  rw [Lp.eNorm_def,eLpNorm_congr_ae e,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (nz p) hp
      (show AEStronglyMeasurable (fun y => u (x,y)) μ from ((Lp.stronglyMeasurable u).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable),
    ← ENNReal.rpow_mul,one_div,inv_mul_cancel₀ (ENNReal.toReal_pos (nz p) hp).ne',
    ENNReal.rpow_one]

theorem slice_mem (u : Global μ p) : MemLp (slice u) p volume := by
  rw [MemLp,inhmgELpNorm_eq_eLpNorm Fact.out,slice_norm hp]
  exact (Lp.memLp u).eLpNorm_lt_top

def bundle (u : Global μ p) : Bundle μ p := (slice_mem hp u).toLp _

theorem bundle_ae (u : Global μ p) :
    ∀ᵐ x : ℝ, ⇑(bundle hp u x) =ᵐ[μ] fun y => u (x,y) := by
  filter_upwards [(slice_mem hp u).coeFn_toLp,slice_ae hp u] with x a b
  rw [bundle,a]
  exact b

def split : Global μ p →ₗᵢ[ℝ] Bundle μ p where
  toFun := bundle hp
  map_add' u v := by
    apply Lp.ext
    filter_upwards [bundle_ae hp (u+v),bundle_ae hp u,bundle_ae hp v,
      Lp.coeFn_add (bundle hp u) (bundle hp v),Measure.ae_ae_of_ae_prod (Lp.coeFn_add u v)]
      with x l a b c d
    rw [c,Pi.add_apply]
    apply Lp.ext
    exact l.trans (EventuallyEq.trans d ((a.add b).symm.trans (Lp.coeFn_add _ _).symm))
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [bundle_ae hp (c • u),bundle_ae hp u,
      Lp.coeFn_smul c (bundle hp u),Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c u)]
      with x l a b d
    rw [RingHom.id_apply,b,Pi.smul_apply]
    apply Lp.ext
    filter_upwards [l,a,d,Lp.coeFn_smul c (bundle hp u x)] with y i j k r
    rw [i,k,r,Pi.smul_apply,Pi.smul_apply,j]
  norm_map' u := by
    change ‖bundle hp u‖ = ‖u‖
    rw [← toReal_eNorm,← toReal_eNorm, Lp.eNorm_def,Lp.eNorm_def,bundle,
      eLpNorm_congr_ae (slice_mem hp u).coeFn_toLp,slice_norm hp]

omit [IsSeparable μ] in
theorem tensor (u : Lp ℝ p (volume : Measure ℝ)) (v : Fiber μ p) :
    MemLp (fun z : ℝ × Ω => u z.1 * v z.2) p (volume.prod μ) := by
  have a := (Lp.stronglyMeasurable u).measurable
  have b := (Lp.stronglyMeasurable v).measurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp
    (show AEStronglyMeasurable (fun z : ℝ × Ω => u z.1 * v z.2) (volume.prod μ) from ((a.comp measurable_fst).mul (b.comp measurable_snd)).aestronglyMeasurable)]
  simp_rw [eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  rw [lintegral_prod_mul (show AEMeasurable (fun x => ‖u x‖ₑ ^ p.toReal) volume by fun_prop)
    (show AEMeasurable (fun x => ‖v x‖ₑ ^ p.toReal) μ by fun_prop)]
  exact ENNReal.mul_lt_top
    ((memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp a.aestronglyMeasurable).mp (Lp.memLp u))
    ((memLp_iff_lintegral_rpow_eNorm_lt_top (nz p) hp b.aestronglyMeasurable).mp (Lp.memLp v))

theorem onto : Function.Surjective (split (μ:=μ) hp) := by
  intro v
  refine Lp.induction hp (fun z => z ∈ range (split (μ:=μ) hp)) ?_ ?_
    (split (μ:=μ) hp).isometry.isClosedEmbedding.isClosed_range v
  · intro c s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    let u := indicatorConstLp p hs hμ.ne (1 : ℝ)
    let r := tensor hp u c
    refine ⟨r.toLp _,?_⟩
    apply Lp.ext
    have e : ⇑u =ᵐ[volume] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    have g : ⇑(indicatorConstLp p hs hμ.ne c) =ᵐ[volume] s.indicator (fun _ => c) :=
      indicatorConstLp_coeFn
    filter_upwards [e,g,bundle_ae hp (r.toLp _),Measure.ae_ae_of_ae_prod r.coeFn_toLp]
      with x a b d l
    rw [b]
    apply Lp.ext
    refine d.trans (EventuallyEq.trans l ?_)
    by_cases hx : x ∈ s
    · simp [a,hx]
    · simp [a,hx]
      exact (Lp.coeFn_zero ℝ p μ).symm
  · rintro f g a b _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [map_add,hx,hy]⟩

def curry : Global μ p ≃ₗᵢ[ℝ] Bundle μ p := LinearIsometryEquiv.ofSurjective (split (μ:=μ) hp) (onto hp)

theorem curry_ae (u : Global μ p) :
    ∀ᵐ x : ℝ, ⇑(curry hp u x) =ᵐ[μ] fun y => u (x,y) := bundle_ae hp u


end TimeFiber
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
