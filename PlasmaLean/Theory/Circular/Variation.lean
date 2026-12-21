/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Circular.Rotation
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# A moving-endpoint first variation for bounce actions

Use an affine pullback to the initial bracket. The derivative of that
pullback is regular even when the derivative at fixed position is
singular at a turning point. Their difference is an exact derivative.
-/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Variation
open Real Set Filter MeasureTheory
open scoped Topology



variable {a b r : ℝ} {F D : ℝ → ℝ → ℝ}

private theorem slice {x : ℝ} (h : ContinuousOn (Function.uncurry F) (Icc (-r) r ×ˢ Icc a b))
    (hx : x ∈ Icc (-r) r) : ContinuousOn (F x) (Icc a b) :=
  h.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx,ht⟩)

/-- Differentiation on a fixed bracket with jointly continuous integrand and
parameter derivative up to the endpoints. -/
theorem fixed (hab : a < b) (hr : 0 < r)
    (hf : ContinuousOn (Function.uncurry F) (Icc (-r) r ×ˢ Icc a b))
    (hd : ContinuousOn (Function.uncurry D) (Icc (-r) r ×ˢ Icc a b))
    (h : ∀ x ∈ Icc (-r) r, ∀ t ∈ Icc a b, HasDerivAt (fun p => F p t) (D x t) x) :
    HasDerivAt (fun p => ∫ t in a..b, F p t) (∫ t in a..b, D 0 t) 0 := by
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have hs : Icc (-r) r ∈ 𝓝 0 := Icc_mem_nhds (by linarith) hr
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hi : Integrable (fun _ : ℝ => M) (volume.restrict (Icc a b)) := by
    exact continuousOn_const.integrableOn_compact isCompact_Icc
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) hs
    (Filter.eventually_of_mem hs fun _ hx =>
      (slice hf hx).aestronglyMeasurable measurableSet_Icc)
    ((slice hf h0).integrableOn_compact isCompact_Icc)
    ((slice hd h0).aestronglyMeasurable measurableSet_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht x hx => hM (x,t) ⟨hx,ht⟩)
    hi ((ae_restrict_mem measurableSet_Icc).mono fun t ht x hx => h x hx t ht)
  simpa only [intervalIntegral.integral_of_le hab.le, integral_Icc_eq_integral_Ioc] using he.2

private theorem pair {x y : ℝ → ℝ} {dx dy t : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => (x s, y s)) (dx,dy) t := by
  simpa using (hx.hasFDerivAt.prodMk hy.hasFDerivAt).hasDerivAt

variable {k l : ℝ → ℝ} {dk dl : ℝ}

/-- The density obtained by transporting the moving bracket to its
initial interval. -/
def pull (F : ℝ → ℝ → ℝ) (k l : ℝ → ℝ) (p t : ℝ) := k p * F p (k p*t + l p)

private theorem correction {t d g : ℝ}
    (hk : HasDerivAt k dk 0) (hl : HasDerivAt l dl 0) (hk0 : k 0 = 1) (hl0 : l 0 = 0)
    (hf : DifferentiableAt ℝ (Function.uncurry F) (0,t))
    (hd : HasDerivAt (fun p => pull F k l p t) d 0)
    (hg : HasDerivAt (fun p => F p t) g 0) :
    HasDerivAt (fun s => (dk*s + dl)*F 0 s) (d-g) t := by
  let A := fderiv ℝ (Function.uncurry F) (0,t)
  have ha : HasFDerivAt (Function.uncurry F) A (0,t) := hf.hasFDerivAt
  have hs : HasDerivAt (F 0) (A (0,1)) t :=
    ha.comp_hasDerivAt t (pair (hasDerivAt_const t (0:ℝ)) (hasDerivAt_id' t))
  have hp : HasDerivAt (fun p => F p t) (A (1,0)) 0 :=
    ha.comp_hasDerivAt (f := fun p : ℝ => (p,t)) 0 (pair (hasDerivAt_id' 0) (hasDerivAt_const 0 t))
  have hv := pair (hasDerivAt_id' 0) ((hk.mul_const t).add hl)
  have hs0 : HasFDerivAt (Function.uncurry F) A (0,k 0*t+l 0) := by
    simpa [hk0,hl0] using ha
  have he : HasDerivAt (fun p => F p (k p*t + l p)) (A (1, dk*t+dl)) 0 :=
    hs0.comp_hasDerivAt (f := fun p => (p,k p*t+l p)) 0 hv
  have h1 := hd.unique (hk.mul he)
  have h2 := hg.unique hp
  have h3 : A (1, dk*t+dl) = A (1,0) + (dk*t+dl)*A (0,1) := by
    rw [show ((1, dk*t+dl) : ℝ × ℝ) = (1,0) + (dk*t+dl) • (0,1) by ext <;> simp,
      map_add, map_smul, smul_eq_mul]
  rw [h3,hk0,hl0,one_mul,one_mul,add_zero] at h1
  convert (((hasDerivAt_id' t).const_mul dk).add_const dl).mul hs using 1
  rw [h1,h2]
  ring

/-- Differentiating with moving zeros. Only the *pulled* density is assumed
regular up to the endpoints. The fixed-position derivative can diverge there
provided its integral exists. -/
theorem moving {g : ℝ → ℝ} (hab : a < b) (hr : 0 < r)
    (hk : HasDerivAt k dk 0) (hl : HasDerivAt l dl 0) (hk0 : k 0 = 1) (hl0 : l 0 = 0)
    (ha : F 0 a = 0) (hb : F 0 b = 0)
    (hf : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (Function.uncurry F) (0,t))
    (hg : ∀ t ∈ Ioo a b, HasDerivAt (fun p => F p t) (g t) 0)
    (ig : IntervalIntegrable g volume a b)
    (hc : ContinuousOn (Function.uncurry (pull F k l)) (Icc (-r) r ×ˢ Icc a b))
    (hd : ContinuousOn (Function.uncurry D) (Icc (-r) r ×ˢ Icc a b))
    (hdp : ∀ p ∈ Icc (-r) r, ∀ t ∈ Icc a b,
      HasDerivAt (fun q => pull F k l q t) (D p t) p) :
    HasDerivAt (fun p => ∫ t in (k p*a+l p)..(k p*b+l p), F p t) (∫ t in a..b, g t) 0 := by
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have cf : ContinuousOn (F 0) (Icc a b) := by
    rw [show F 0 = pull F k l 0 by ext; simp [pull,hk0,hl0]]
    exact slice hc h0
  have id' : IntervalIntegrable (D 0) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
      ((slice hd h0).integrableOn_compact isCompact_Icc)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (f := fun t => (dk*t+dl)*F 0 t) ((by fun_prop : ContinuousOn (fun t => dk*t+dl) (Icc a b)).mul cf)
    (fun t ht => correction hk hl hk0 hl0 (hf t ht) (hdp 0 h0 t (Ioo_subset_Icc_self ht)) (hg t ht))
    (id'.sub ig)
  rw [intervalIntegral.integral_sub id' ig, ha, hb, mul_zero, mul_zero, sub_zero,
    sub_eq_zero] at he
  rw [← he]
  apply (fixed hab hr hc hd hdp).congr_of_eventuallyEq
  filter_upwards with p
  simp only [pull, intervalIntegral.integral_const_mul]
  exact (intervalIntegral.smul_integral_comp_mul_add (a := a) (b := b) (F p) (k p) (l p)).symm

/-- A weighted, clipped, one-pass bounce integrand. -/
def density (B L : ℝ → ℝ → ℝ) (h p t : ℝ) : ℝ := L p t * √(h-B p t)

/-- At fixed angle the arclength term and field term combine to give
exactly the weight from the rotating-axis calculation. -/
theorem direct {B L : ℝ → ℝ → ℝ} {β θ t z : ℝ} (h0 : 0 < β - cos t)
    (ht : β - cos t < β - cos θ)
    (b : B 0 t = β - cos t) (l0 : L 0 t = 1)
    (db : HasDerivAt (fun p => B p t) (-(β-cos t)*(z/√(β-cos t))) 0)
    (dl' : HasDerivAt (fun p => L p t) (z/√(β-cos t)) 0) :
    HasDerivAt (fun p => density B L (β-cos θ) p t) (Rotation.weight β θ t*z) 0 := by
  have he : 0 < β - cos θ - (β - cos t) := sub_pos.mpr ht
  have hd := (db.const_sub (β-cos θ)).sqrt (by rw [b]; exact he.ne')
  convert dl'.mul hd using 1
  · rfl
  rw [l0,b]
  unfold Rotation.weight
  dsimp
  field_simp
  rw [sq_sqrt he.le]
  ring

/-- A checkable simple-root factorization. The Jacobian and arclength
factor are absorbed in A, and the square-root zeros are explicit.
The representation is required locally in p, including at ±r. -/
structure Factored (F : ℝ → ℝ → ℝ) (k l : ℝ → ℝ) (a b r : ℝ) where
  A : ℝ → ℝ → ℝ
  A' : ℝ → ℝ → ℝ
  cont : ContinuousOn (Function.uncurry A) (Icc (-r) r ×ˢ Icc a b)
  cont' : ContinuousOn (Function.uncurry A') (Icc (-r) r ×ˢ Icc a b)
  deriv : ∀ p ∈ Icc (-r) r, ∀ t ∈ Icc a b, HasDerivAt (fun q => A q t) (A' p t) p
  factor : ∀ p ∈ Icc (-r) r, ∀ t ∈ Icc a b, ∀ᶠ q in 𝓝 p,
    pull F k l q t = A q t * √((t-a)*(b-t))

/-- Factorization discharges joint regularity of the pulled density
and the vanishing boundary conditions. -/
theorem Factored.variation (H : Factored F k l a b r)
    {g : ℝ → ℝ} (hab : a < b) (hr : 0 < r)
    (hk : HasDerivAt k dk 0) (hl : HasDerivAt l dl 0) (hk0 : k 0 = 1) (hl0 : l 0 = 0)
    (hf : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (Function.uncurry F) (0,t))
    (hg : ∀ t ∈ Ioo a b, HasDerivAt (fun p => F p t) (g t) 0)
    (ig : IntervalIntegrable g volume a b) :
    HasDerivAt (fun p => ∫ t in (k p*a+l p)..(k p*b+l p), F p t) (∫ t in a..b, g t) 0 := by
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  have ha : F 0 a = 0 := by
    simpa [pull,hk0,hl0] using (H.factor 0 h0 a (left_mem_Icc.mpr hab.le)).self_of_nhds
  have hb : F 0 b = 0 := by
    simpa [pull,hk0,hl0] using (H.factor 0 h0 b (right_mem_Icc.mpr hab.le)).self_of_nhds
  have hs : ContinuousOn (fun z : ℝ × ℝ => √((z.2-a)*(b-z.2))) (Icc (-r) r ×ˢ Icc a b) :=
    by fun_prop
  apply moving (D := fun p t => H.A' p t * √((t-a)*(b-t))) hab hr hk hl hk0 hl0 ha hb hf hg ig
  · exact (H.cont.mul hs).congr (fun z hz => (H.factor z.1 hz.1 z.2 hz.2).self_of_nhds)
  · exact H.cont'.mul hs
  · intro p hp t ht
    exact ((H.deriv p hp t ht).mul_const _).congr_of_eventuallyEq (H.factor p hp t ht)

/-- Main moving-mirror formula specialized to the variational response
of the circular axis. A cancellation of the response then gives zero
derivative of the actual one-parameter family of one-pass integrals. -/
theorem circular {B L : ℝ → ℝ → ℝ} {θ n a₀ w x y : ℝ}
    (H : Factored (density B L (2-cos θ)) k l (-θ) θ r)
    (hθ : θ ∈ Ioo 0 π) (hr : 0 < r)
    (hk : HasDerivAt k dk 0) (hl : HasDerivAt l dl 0) (hk0 : k 0 = 1) (hl0 : l 0 = 0)
    (hf : ∀ t ∈ Ioo (-θ) θ,
      DifferentiableAt ℝ (Function.uncurry (density B L (2-cos θ))) (0,t))
    (base : ∀ t ∈ Ioo (-θ) θ, B 0 t = 2-cos t ∧ L 0 t = 1)
    (db : ∀ t ∈ Ioo (-θ) θ, HasDerivAt (fun p => B p t)
      (-(2-cos t)*(Rotation.X n a₀ w x y t/√(2-cos t))) 0)
    (dL : ∀ t ∈ Ioo (-θ) θ, HasDerivAt (fun p => L p t)
      (Rotation.X n a₀ w x y t/√(2-cos t)) 0)
    (ig : IntervalIntegrable (fun t => Rotation.weight 2 θ t * Rotation.X n a₀ w x y t)
      volume (-θ) θ) :
    HasDerivAt (fun p => ∫ t in (k p*(-θ)+l p)..(k p*θ+l p), L p t * √(2-cos θ-B p t))
      (Rotation.response n a₀ w 2 θ x y) 0 := by
  apply H.variation (by linarith [hθ.1]) hr hk hl hk0 hl0 hf _ ig
  intro t ht
  have hl' := abs_lt.mpr ht
  have hc := strictAntiOn_cos ⟨abs_nonneg t,(hl'.trans hθ.2).le⟩ ⟨hθ.1.le,hθ.2.le⟩ hl'
  rw [cos_abs] at hc
  exact direct (by linarith [cos_le_one t]) (by linarith) (base t ht).1 (base t ht).2
    (db t ht) (dL t ht)

end PlasmaLean.Circular.Variation
