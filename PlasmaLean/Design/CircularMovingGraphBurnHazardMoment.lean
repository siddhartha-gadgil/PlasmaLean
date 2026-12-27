/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnHazardTangent

/-! # Supporting exponentials for velocity-selective depletion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S s t : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}

/-- Launch-event inputs, in unnormalised form to avoid division by the
total kernel mass. The daughter excess over 3500 keV is ξ. -/
structure LaunchExcess (ρ : Measure X) (w ξ : X → ℝ) (m : ℝ) : Prop where
  mean : m ∈ Icc (0:ℝ) 69.1
  excess : ∀ z, ξ z ∈ Icc (0:ℝ) 400
  measurable : Measurable ξ
  centered : (∫ z, w z*(ξ z-m) ∂ρ) = 0
  variance : (∫ z, w z*((ξ z-m)^2-300) ∂ρ) ≤ 0

omit [IsProbabilityMeasure μ] in
theorem alpha_moment {w ξ z f : X → ℝ} {m : ℝ} (ex : LaunchExcess μ w ξ m)
    (iw : Integrable w μ) (pw : ∀ x, 0 ≤ w x) (mz : Measurable z)
    (hz : ∀ x, z x ∈ Icc 0.17 1)
    (log : -(0.43:ℝ)*(∫ x, w x ∂μ) ≤ ∫ x, w x*Real.log (z x) ∂μ)
    (if' : Integrable f μ) (upper : ∀ x, f x ≤ w x*(ξ x*(∫ p in (0:ℝ)..1, z x^p))) :
    (∫ x, f x ∂μ) ≤ 88.2 * ∫ x, w x*z x ∂μ := by
  have b (x) : |ξ x-m| ≤ 400 := by
    rw [abs_le]; constructor <;> linarith [(ex.excess x).1,(ex.excess x).2,ex.mean.1,ex.mean.2]
  have iz := iw.mul_bdd mz.aestronglyMeasurable (c:=1) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [(hz x).1] : 0 ≤ z x)]
    exact (hz x).2)
  have il := iw.mul_bdd mz.log.aestronglyMeasurable (c := -Real.log 0.17)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonpos (Real.log_nonpos (by linarith [(hz x).1]) (hz x).2)]
      exact neg_le_neg (Real.log_le_log (by norm_num) (hz x).1))
  have i1 := iw.mul_bdd (ex.measurable.sub measurable_const).aestronglyMeasurable
    (c:=400) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact b x)
  have i2 : Integrable (fun x => w x*((ξ x-m)^2-300)) μ := by
    apply iw.mul_bdd (((ex.measurable.sub measurable_const).pow_const 2).sub
      measurable_const).aestronglyMeasurable (c:=160000)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_le]
    simp only [Pi.sub_apply]
    constructor <;> nlinarith [sq_nonneg (ξ x-m),sq_le_sq.mpr (show |ξ x-m| ≤ |400| by
      simpa using b x)]
  let A := tangentA 0.43
  let B := tangentB 0.43
  let L := (88.2-B*m)*Real.exp (-0.43)
  have pl : 0 ≤ L := mul_nonneg (by
    unfold B
    linarith only [mul_le_mul tangent_constants.2.2.2 ex.mean.2 ex.mean.1 (by norm_num)]) (Real.exp_pos _).le
  have ie := (iz.const_mul 88.2).add (i1.const_mul A)
  have iv := ie.add (i2.const_mul (B/164))
  have im := il.add (iw.const_mul 0.43)
  have cmp := integral_mono if' (iv.sub (im.const_mul L)) (fun x =>
    (upper x).trans (by
      convert mul_le_mul_of_nonneg_left (alpha_certificate
        (show z x ∈ Ioc (0:ℝ) 1 from ⟨by linarith [(hz x).1],(hz x).2⟩)
        (ex.excess x).1 ex.mean) (pw x) using 1
      simp only [Pi.add_apply,Pi.sub_apply,L,A,B]
      ring))
  erw [integral_sub iv (im.const_mul L),integral_add ie (i2.const_mul _),
    integral_add (iz.const_mul _) (i1.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,integral_add il (iw.const_mul _),integral_const_mul,
    ex.centered] at cmp
  have pb : 0 ≤ B := tangent_constants.2.2.1
  linarith only [cmp,mul_nonpos_of_nonneg_of_nonpos (div_nonneg pb
    (by norm_num : (0:ℝ) ≤ 164)) ex.variance,mul_le_mul_of_nonneg_left log pl]


/-- Integrated excess daughter energy over 3500 keV per event. The input
power can be any continuous lower reading of this excess. -/
theorem excess_prefix (d : Depletion μ ν q S k u v) {ξ : X × Y → ℝ} {m : ℝ}
    (ex : LaunchExcess (μ.prod ν) k ξ m)
    (hg : effective μ ν q k u v 0 ≤ 0.043)
    {P : ℝ → ℝ} (cp : ContinuousOn P (Icc 0 S))
    (obs : ∀ r ∈ Icc 0 S, P r ≤ q/4 * ∫ z, k z * (ξ z * survive u v r z) ∂μ.prod ν)
    (ht : t ∈ Icc 0 S) :
    (∫ r in (0:ℝ)..t, P r) ≤ 88.2*t*eventRate μ ν q k u v t := by
  let ρ := volume.restrict (Ioc (0:ℝ) 1)
  let Z := survive u v t
  let F := fun (p : ℝ) z => k z*(ξ z*(Z z ^ p))
  have mz : Measurable Z := ((d.du t ht).1.comp measurable_fst).mul
    ((d.dv t ht).1.comp measurable_snd)
  have bz (z) : Z z ∈ Icc 0.17 1 := survive_bounds d ht z
  have bF (p : ℝ) (hp : 0 ≤ p) (z) : ‖F p z‖ ≤ 16.9*400 := by
    have n : 0 ≤ Z z := by linarith [(bz z).1]
    have j := Real.rpow_nonneg n p
    have l := ex.excess z
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (d.range z).1 (mul_nonneg l.1 j))]
    exact mul_le_mul (d.range z).2 ((mul_le_of_le_one_right l.1
      (Real.rpow_le_one n (bz z).2 hp)).trans l.2) (mul_nonneg l.1 j) (by norm_num)
  have iF : Integrable (Function.uncurry F) (ρ.prod (μ.prod ν)) := by
    apply Integrable.of_bound ((d.kernel.comp measurable_snd).mul
      ((ex.measurable.comp measurable_snd).mul
        ((mz.comp measurable_snd).pow measurable_fst))).aestronglyMeasurable (16.9*400)
    have ar : ∀ᵐ p ∂ρ, p ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=μ.prod ν)).ae ar] with z hz
    exact bF z.1 hz.1.le z.2
  have iw : Integrable k (μ.prod ν) :=
    .of_bound d.kernel.aestronglyMeasurable 16.9 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (d.range x).1]; exact (d.range x).2)
  have lo := survive_mean d hg ht
  have low := le_trans (mul_le_mul_of_nonneg_right
    (by linarith [ht.2,d.duration.2] : -(0.43:ℝ) ≤ -(t*0.043))
    (integral_nonneg (μ:=μ.prod ν) (fun z => (d.range z).1))) lo
  have av := alpha_moment ex iw (fun z => (d.range z).1) mz bz low iF.integral_prod_right
    (fun z => by
      simp only [Function.uncurry,F,ρ,intervalIntegral.integral_of_le zero_le_one,
        integral_const_mul,le_refl])
  have sub (p) (hp : p ∈ Icc (0:ℝ) 1) : p*t ∈ Icc 0 S :=
    ⟨mul_nonneg hp.1 ht.1,(mul_le_of_le_one_left ht.1 hp.2).trans ht.2⟩
  have c : ContinuousOn (fun p => P (p*t)) (Icc (0:ℝ) 1) :=
    cp.comp (continuousOn_id.mul continuousOn_const) sub
  have pq : 0 ≤ q/4 := by linarith [d.scale.1]
  have step : (∫ p, P (p*t) ∂ρ) ≤ ∫ p, q/4*(∫ z, F p z ∂μ.prod ν) ∂ρ := by
    refine integral_mono_ae ((c.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (iF.integral_prod_left.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with p hp
    have h := Ioc_subset_Icc_self hp
    have r := sub p h
    refine (obs _ r).trans (mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ ?_) pq)
    · exact iw.mul_bdd (ex.measurable.mul (((d.du _ r).1.comp measurable_fst).mul
        ((d.dv _ r).1.comp measurable_snd))).aestronglyMeasurable (c:=400)
        (ae_of_all _ fun z => by
          have l := survive_bounds d r z
          change ‖ξ z * survive u v (p*t) z‖ ≤ _
          rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ex.excess z).1 (by linarith [l.1]))]
          exact (mul_le_of_le_one_right (ex.excess z).1 l.2).trans (ex.excess z).2)
    · exact .of_bound (d.kernel.mul (ex.measurable.mul
        (mz.pow measurable_const))).aestronglyMeasurable _ (ae_of_all _ (bF p h.1))
    · exact fun z => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (survive_power d ht h z) (ex.excess z).1) (d.range z).1
  rw [integral_const_mul,integral_integral_swap iF] at step
  have scale := intervalIntegral.smul_integral_comp_mul_right (a:=0) (b:=1) P t
  rw [zero_mul,one_mul,smul_eq_mul,intervalIntegral.integral_of_le zero_le_one] at scale
  rw [← scale]
  refine le_trans (mul_le_mul_of_nonneg_left
    (step.trans (mul_le_mul_of_nonneg_left av pq)) ht.1) ?_
  simp only [eventRate,Z,survive,mul_assoc]
  exact le_of_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn
