/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumSquare

/-! # Streaming identity for velocity averaging -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime Channel BoundedBox)
theorem Represents.box {F : XP → ℝ} {i : Fin 6} {w : ℝ → Total} {T C : ℝ}
    (r : Represents T i w F) (mf : Measurable F)
    (bd : ∀ t ∈ Icc 0 T, ∀ᵐ z ∂ν, ‖w t z‖ ≤ C)
    {χ : Spacetime → ℂ} (sub : tsupport χ ⊆ slab T) (P : ℝ) :
    BoundedBox χ P C (fun z => F z) := by
  let pred := fun z : (ℝ × Space) × Space =>
    z.1.1 ∈ Ioc 0 T → ‖F (WithLp.toLp 2 z.1,z.2)‖ ≤ C
  have mp := (WithLp.volume_preserving_toLp ℝ Space).prod (MeasurePreserving.id (volume : Measure Space))
  have ms : MeasurableSet {z | pred z} :=
    (measurableSet_Ioc.preimage measurable_fst.fst).imp
      (measurableSet_le (mf.comp mp.measurable).norm measurable_const)
  have a : ∀ᵐ z ∂volume.prod volume, pred z := by
    rw [Measure.volume_eq_prod]
    have k : ∀ᵐ z ∂(volume : Measure ℝ).prod ((volume : Measure Space).prod volume),
        pred (MeasurableEquiv.prodAssoc.symm z) := by
      apply (Measure.ae_prod_iff_ae_ae (ms.preimage MeasurableEquiv.prodAssoc.symm.measurable)).mpr
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp r] with t e
      by_cases g : t ∈ Ioc 0 T
      · apply (Measure.ae_prod_iff_ae_ae ((ms.preimage MeasurableEquiv.prodAssoc.symm.measurable).preimage (measurable_const.prodMk measurable_id))).mpr
        filter_upwards [e g,Measure.ae_ae_of_ae_prod (bd t (Ioc_subset_Icc_self g))] with x l b
        filter_upwards [l,Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod b) i] with v d h
        intro _
        change ‖F (WithLp.toLp 2 (t,x),v)‖ ≤ C
        rw [d]
        exact h
      exact Eventually.of_forall (fun _ h => (g h).elim)
    exact (measurePreserving_prodAssoc _ _ _).quasiMeasurePreserving.ae k
  have b := ((WithLp.volume_preserving_ofLp ℝ Space).prod
    (MeasurePreserving.id (volume : Measure Space))).quasiMeasurePreserving.ae a
  refine ⟨Complex.measurable_ofReal.comp mf,?_⟩
  filter_upwards [ae_mono (Measure.prod_mono le_rfl
    (show Average.ν P ≤ (volume : Measure Space) from Measure.restrict_le_self)) b] with z e
  intro hz
  rw [Complex.norm_real]
  exact e (Ioo_subset_Ioc_self (sub hz.1))

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)

section
variable {Q₁ Q₂ : Flight.Field} (w₀ : KineticPath a h m pm p Q₁ Q₂ δ x₀ f)

include w₀ in
theorem KineticPath.density_bounds (i : Fin 6) {F A : XP → ℝ}
    (ri : Represents T i f F) (ra : Represents T i (fun t => a.spatial t (f t) - ρ • f t) A)
    (mf : Measurable F) (ma : Measurable A)
    {χ : Spacetime → ℂ} (sub : tsupport χ ⊆ slab T) (L : ℝ)
    {C : ℝ} (j : M+T*N ≤ C) (l : ρ*(M+T*N)+N ≤ C) :
    BoundedBox χ L C (fun z => F z) ∧
    ∀ Y ch, BoundedBox χ L C
      (clippedChannels (fun j z => (coefficient F A Y j z : ℂ)) ch) := by
  have bf := ri.box mf (C:=C) (fun t ht => Eventually.mono (w₀.box t ht) (fun _ hz => by
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2.trans ((add_le_add_right (mul_le_mul_of_nonneg_right ht.2 a.safe.growth) M).trans j))) sub L
  have ba : BoundedBox χ L C (fun z => A z) := by
    apply ra.box ma _ sub
    intro t ht
    have d := w₀.box t ht
    have b := (RelFiber.lift_safe ENNReal.one_ne_top a.joint a.lip a.zero a.safe).gain t ht _ d
    filter_upwards [d,b,Lp.coeFn_sub (a.spatial t (f t)) (ρ • f t),Lp.coeFn_smul ρ (f t)]
      with z h₁ h₂ d₁ d₂
    rw [d₁,Pi.sub_apply,d₂,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_le]
    have k := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right ht.2 a.safe.growth) M) a.safe.loss
    have y : a.spatial t (f t) z ∈ Icc 0 (ρ*(M+t*N)+N) := h₂
    constructor <;> linarith [a.safe.growth,y.1,y.2,mul_nonneg a.safe.loss h₁.1,
      mul_le_mul_of_nonneg_left h₁.2 a.safe.loss]
  have neg {U : XP → ℝ} (b : BoundedBox χ L C (fun z => U z)) :
      BoundedBox χ L C (fun z => ((-U z:ℝ) : ℂ)) :=
    ⟨by simp only [Complex.ofReal_neg]; exact b.1.neg,
      b.2.mono fun z h hz => by simpa using h hz⟩
  refine ⟨bf,?_⟩
  rintro Y (_|(_|i))
  · exact neg ba
  · exact neg bf
  exact ⟨measurable_const,Eventually.of_forall fun _ _ => by
    change ‖(0:ℂ)‖ ≤ C; rw [norm_zero]; exact (add_nonneg a.safe.start.le (mul_nonneg p a.safe.growth)).trans j⟩

end

include r in
theorem density_bounds (i : Fin 6) {F A : XP → ℝ}
    (ri : Represents T i f F) (ra : Represents T i (fun t => a.spatial t (f t) - ρ • f t) A)
    (mf : Measurable F) (ma : Measurable A)
    {χ : Spacetime → ℂ} (sub : tsupport χ ⊆ slab T) (L : ℝ)
    {C : ℝ} (j : M+T*N ≤ C) (l : ρ*(M+T*N)+N ≤ C) :
    BoundedBox χ L C (fun z => F z) ∧
    ∀ Y ch, BoundedBox χ L C
      (clippedChannels (fun j z => (coefficient F A Y j z : ℂ)) ch) :=
  r.kineticPath.density_bounds i ri ra mf ma sub L j l

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
