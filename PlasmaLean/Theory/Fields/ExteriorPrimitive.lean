/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.TorusFlow
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
public import TauCeti.Analysis.Contour.Winding.Number.Degree
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.JordanCurve

/-!
# The class of a periodic flow on the torus is primitive

Let a periodic `C¹` field on `ℝ²` have a flow in which every point returns modulo `ℤ²` exactly
at the multiples of `A > 0`, with `Φ_A p = p + k` for one lattice vector `k ≠ 0`
(`TorusFlow.common_period`, `MagneticTorus.orbit_class`). Then `k` is **primitive**: if
`k = m k'` with `k' ∈ ℤ²`, then `m = ±1` (`primitive_class`). This is the fact that a simple
closed curve on a torus has primitive class, in the case of the orbits of a periodic flow.

The proof maps the cylinder `ℝ² / ℤ k` to `ℂ \ {0}` by `ψ x = exp (2π (i u(x) − v(x)))`, where
`(u, v)` are the coordinates of `x` along `k` and `Jk`. An orbit becomes a Jordan curve `C₀`
that winds once around `0`, so `0` lies in its filled hull `H₀`. Translation by `k'` becomes
the rotation by `ω = exp (2πi / m)`, which carries `C₀` to a disjoint Jordan curve `C₁`. Then
either `ω H₀ ⊆ H₀` or `H₀ ⊆ ω H₀`; as `ω^m = 1` this forces `ω H₀ = H₀`, hence `ω C₀ = C₀`
(the frontier of `H₀` is `C₀`), contradicting `C₀ ∩ C₁ = ∅`.
-/

open Set Filter Topology Real Complex
open TauCeti

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.TorusFlow

open TauCeti.Contour in
/-- The continuous argument of a closed `C¹` curve does not change about a point outside its
filled hull. -/
theorem lift_sub_eq_zero_of_notMem {c : ℝ → ℂ} {θ : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (hcl : c 1 = c 0) (hz : (0 : ℂ) ∉ filledHull (c '' Icc 0 1)) (hθc : Continuous θ)
    (hθ : ∀ t, c t = (‖c t‖ : ℂ) * Complex.exp (θ t * I)) : θ 1 - θ 0 = 0 := by
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, c s ≠ 0 := fun s hs h =>
    hz (subset_filledHull ⟨s, hs, h⟩)
  have hdir : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (θ s * I) = c s / (‖c s‖ : ℂ) := fun s hs => by
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne s hs))), mul_comm]
    exact (hθ s).symm
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let P : Path (c 0) (c 0) :=
    { toFun := fun t => c t
      continuous_toFun := hc.continuous.comp continuous_subtype_val
      source' := by simp
      target' := by simp [hcl] }
  have hθ₁ : Continuous fun t : unitInterval => θ t := hθc.comp continuous_subtype_val
  let p : Path (Circle.exp (θ 0)) (Circle.exp (θ 0)) :=
    { toFun := fun t => Circle.exp (θ t)
      continuous_toFun := Circle.exp.continuous.comp hθ₁
      source' := by simp
      target' := by
        apply Subtype.ext
        simp only [Set.Icc.coe_one, Circle.coe_exp]
        rw [hdir _ h1mem, hdir _ h0mem, hcl] }
  have hext : ∀ t ∈ Icc (0 : ℝ) 1, P.extend t = c t := fun t ht => by
    rw [Path.extend_apply P ht]
    rfl
  have hPC1 : TauCeti.IsPiecewiseC1On P.extend 0 1 := by
    refine TauCeti.isPiecewiseC1On_iff.mpr
      ⟨P.continuous_extend.continuousOn, ∅, by simp, fun a b hab _ => ?_⟩
    refine hc.contDiffOn.congr fun t ht => hext t ?_
    have := hab ht
    rwa [uIcc_of_le zero_le_one] at this
  have havoid : ∀ t : unitInterval, P t ≠ 0 := fun t => hne t t.2
  have hp : ∀ t : unitInterval, (p t : ℂ) = (P t - 0) / (‖P t - 0‖ : ℂ) := fun t => by
    change (Circle.exp (θ t) : ℂ) = (c t - 0) / (‖c t - 0‖ : ℂ)
    rw [sub_zero, Circle.coe_exp, hdir _ t.2]
  have hdeg := windingNumber_eq_degree_of_eq_div_norm P p hPC1 havoid hp
  have hsub := Circle.sub_eq_degree_mul p hθ₁ fun _ => rfl
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero] at hsub
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1)
  have hlip : LipschitzOnWith (Real.toNNReal C) c (uIcc 0 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_uIcc 0 1)
      (fun t _ => ((hc.differentiable one_ne_zero) t).hasDerivAt.hasDerivWithinAt)
      fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    rw [uIcc_of_le zero_le_one] at ht
    exact (hC t ht).trans (Real.le_coe_toNNReal C)
  have hac := hlip.absolutelyContinuousOnInterval
  have hw := hac.windingNumber_eq_zero_of_notMem_filledHull hcl.symm
    (by rwa [uIcc_of_le zero_le_one])
  have hcongr : windingNumber P.extend 0 1 0 = windingNumber c 0 1 0 :=
    windingNumber_congr_curve fun t ht => hext t (by
      rw [Set.uIoo_of_le zero_le_one] at ht
      exact Ioo_subset_Icc_self ht)
  have hd : Circle.degree p = 0 := by
    have := hdeg.symm.trans (hcongr.trans hw)
    exact_mod_cast this
  rw [hsub, hd]
  simp

/-- Rotation about `0` commutes with filling. -/
theorem filledHull_mul {ω : ℂ} (hω : ‖ω‖ = 1) (K : Set ℂ) :
    filledHull ((ω * ·) '' K) = (ω * ·) '' filledHull K := by
  have hω0 : ω ≠ 0 := by intro h; simp [h] at hω
  set f : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ω hω0
  have hf : ∀ z, f z = ω * z := fun _ => rfl
  have hiso : Isometry f := Isometry.of_dist_eq fun x y => by
    rw [hf, hf, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hω, one_mul]
  have himg : (ω * ·) '' K = f '' K := rfl
  have hcompl : (f '' K)ᶜ = f '' Kᶜ := (Set.image_compl_eq f.bijective).symm
  have hbdd : ∀ S : Set ℂ, Bornology.IsBounded (f '' S) ↔ Bornology.IsBounded S := fun S => by
    simp only [Metric.isBounded_iff, forall_mem_image, hiso.dist_eq]
  rw [himg, show (ω * ·) '' filledHull K = f '' filledHull K from rfl]
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [f.injective.mem_set_image]
  by_cases hx : x ∈ K
  · exact ⟨fun _ => subset_filledHull hx, fun _ => subset_filledHull (mem_image_of_mem f hx)⟩
  · rw [mem_filledHull_iff, mem_filledHull_iff, hcompl,
      ← f.image_connectedComponentIn (show x ∈ Kᶜ from hx), hbdd]

/-- A closed `C¹` curve is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_of_contDiff {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c) :
    AbsolutelyContinuousOnInterval c 0 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1)
  have hlip : LipschitzOnWith (Real.toNNReal C) c (uIcc 0 1) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_uIcc 0 1)
      (fun t _ => ((hc.differentiable one_ne_zero) t).hasDerivAt.hasDerivWithinAt)
      fun t ht => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    rw [uIcc_of_le zero_le_one] at ht
    exact (hC t ht).trans (Real.le_coe_toNNReal C)
  exact hlip.absolutelyContinuousOnInterval

/-! ## The cylinder map -/

/-- The coordinate of `x` along `k`. -/
def cu (k x : P) : ℝ := (x.1 * k.1 + x.2 * k.2) / (k.1 ^ 2 + k.2 ^ 2)

/-- The coordinate of `x` along `Jk = (−k₂, k₁)`. -/
def cv (k x : P) : ℝ := (x.2 * k.1 - x.1 * k.2) / (k.1 ^ 2 + k.2 ^ 2)

/-- The map `ℝ² / ℤ k → ℂ \ {0}`, `x ↦ exp (2π (i u(x) − v(x)))`. -/
def cyl (k x : P) : ℂ :=
  Complex.exp (((-(2 * π * cv k x) : ℝ) : ℂ) + ((2 * π * cu k x : ℝ) : ℂ) * I)

theorem cyl_add (k x y : P) : cyl k (x + y) = cyl k x * cyl k y := by
  rw [cyl, cyl, cyl, ← Complex.exp_add]
  congr 1
  simp only [cu, cv, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem norm_cyl (k x : P) : ‖cyl k x‖ = Real.exp (-(2 * π * cv k x)) := by
  rw [cyl, Complex.norm_exp]
  simp

theorem cyl_polar (k x : P) :
    cyl k x = (‖cyl k x‖ : ℂ) * Complex.exp ((2 * π * cu k x : ℝ) * I) := by
  rw [norm_cyl, Complex.ofReal_exp, ← Complex.exp_add, cyl]

theorem cyl_zsmul (k x : P) (n : ℤ) : cyl k ((n : ℝ) • x) = cyl k x ^ n := by
  rw [cyl, cyl, ← Complex.exp_int_mul]
  congr 1
  simp only [cu, cv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

theorem cyl_ne_zero (k x : P) : cyl k x ≠ 0 := Complex.exp_ne_zero _

section
variable {k : P} (hk : k ≠ 0)
include hk

theorem normSq_ne_zero : k.1 ^ 2 + k.2 ^ 2 ≠ 0 := by
  intro h
  apply hk
  have h1 : k.1 = 0 := by nlinarith [sq_nonneg k.1, sq_nonneg k.2]
  have h2 : k.2 = 0 := by nlinarith [sq_nonneg k.1, sq_nonneg k.2]
  exact Prod.ext h1 h2

theorem cyl_self : cyl k k = 1 := by
  have hN := normSq_ne_zero hk
  have hu : cu k k = 1 := by rw [cu]; field_simp
  have hv : cv k k = 0 := by rw [cv]; ring
  rw [cyl, hu, hv]
  push_cast
  rw [mul_zero, neg_zero, zero_add, mul_one]
  exact Complex.exp_two_pi_mul_I

/-- Two points with the same image differ by an integer multiple of `k`. -/
theorem exists_eq_of_cyl_eq {x y : P} (h : cyl k x = cyl k y) :
    ∃ n : ℤ, x - y = (n : ℝ) • k := by
  have hN := normSq_ne_zero hk
  have h1 : cyl k (x - y) = 1 := by
    have := cyl_add k (x - y) y
    rw [sub_add_cancel, h] at this
    exact (mul_eq_right₀ (cyl_ne_zero k y)).mp this.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  have hre : -(2 * π * cv k (x - y)) = 0 := by
    have := congrArg Complex.re hn
    simpa using this
  have him : 2 * π * cu k (x - y) = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hv : cv k (x - y) = 0 := by
    have : 2 * π * cv k (x - y) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by positivity)
    · exact h
  have hu : cu k (x - y) = n := by
    have hpi : (2 * π) ≠ 0 := by positivity
    field_simp at him
    linarith
  simp only [cu, cv, Prod.fst_sub, Prod.snd_sub] at hu hv
  rw [div_eq_zero_iff] at hv
  rcases hv with hv | hv
  · refine ⟨n, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
      rw [← hu]
      field_simp
      linear_combination (-k.2) * hv
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
      rw [← hu]
      field_simp
      linear_combination k.1 * hv
  · exact absurd hv hN

end

theorem contDiff_cyl (k : P) : ContDiff ℝ 1 (cyl k) := by
  have ha : ContDiff ℝ 1 (fun x : P => -(2 * π * cv k x)) := by unfold cv; fun_prop
  have hb : ContDiff ℝ 1 (fun x : P => 2 * π * cu k x) := by unfold cu; fun_prop
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ha).add
    ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const))

/-! ## Primitivity -/

section Flow

variable {V : P → P} (hV : PField V)

theorem flow_int_mul {A : ℝ} {k : P} (hkA : ∀ p, flow hV A p = p + k) (n : ℤ) (p : P) :
    flow hV (n * A) p = p + (n : ℝ) • k := by
  have hneg : ∀ q, flow hV (-A) q = q - k := fun q => by
    have := flow_neg_flow hV A (q - k)
    rwa [hkA, sub_add_cancel] at this
  induction n using Int.induction_on generalizing p with
  | zero => simp [flow_zero]
  | succ i ih =>
    rw [show ((i + 1 : ℤ) : ℝ) * A = ((i : ℤ) : ℝ) * A + A by push_cast; ring, flow_add, ih, hkA]
    push_cast
    rw [add_smul, one_smul, add_assoc]
  | pred i ih =>
    rw [show ((-(i : ℤ) - 1 : ℤ) : ℝ) * A = (-(i : ℤ) : ℤ) * A + -A by push_cast; ring,
      flow_add, ih, hneg]
    push_cast
    rw [sub_smul, one_smul, add_sub_assoc]

theorem zsmul_mem_latt (n : ℤ) {j : P} (hj : j ∈ latt) : (n : ℝ) • j ∈ latt := by
  obtain ⟨a, b, rfl⟩ := hj
  exact ⟨n * a, n * b, by ext <;> simp⟩

theorem contDiff_flow_time (p : P) : ContDiff ℝ 1 fun t => flow hV t p := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_flow hV p t).differentiableAt, ?_⟩
  have : deriv (fun t => flow hV t p) = fun t => V (flow hV t p) :=
    funext fun t => (hasDerivAt_flow hV p t).deriv
  rw [this]
  exact hV.contDiff.continuous.comp (continuous_flow_time hV p)

/-- **The class of a periodic flow is primitive.** If every point returns modulo `ℤ²` exactly
at the multiples of `A > 0` and `Φ_A p = p + k`, then `k = m k'` with `k' ∈ ℤ²` forces
`m = ±1`. -/
theorem primitive_class {A : ℝ} (hA : 0 < A) {k : P} (hk : k ∈ latt) (hk0 : k ≠ 0)
    (hkA : ∀ p, flow hV A p = p + k) (hfix : ∀ s p, p ∈ Fix hV s ↔ ∃ n : ℤ, s = n * A)
    {k' : P} (hk' : k' ∈ latt) {m : ℤ} (hm : k = (m : ℝ) • k') : m = 1 ∨ m = -1 := by
  by_contra hm1
  have hm0 : (m : ℝ) ≠ 0 := by
    intro h; apply hk0; rw [hm, h, zero_smul]
  have hk'0 : k' ≠ 0 := by
    rintro rfl; apply hk0; rw [hm, smul_zero]
  -- the orbit of `0` and its image in `ℂ`
  set γ : ℝ → P := fun t => flow hV t 0
  set δ : ℝ → ℂ := fun s => cyl k (γ (A * s))
  have hγs : ∀ s t, γ s = flow hV (s - t) (γ t) := fun s t => by
    simp only [γ]; rw [← flow_add, add_sub_cancel]
  -- returns are multiples of `A`
  have hret : ∀ s t (j : P), j ∈ latt → cyl k (γ s) = cyl k (γ t + j) →
      ∃ i n : ℤ, s - t = i * A ∧ γ s - (γ t + j) = (n : ℝ) • k := fun s t j hj h => by
    obtain ⟨n, hn⟩ := exists_eq_of_cyl_eq hk0 h
    have hmem : γ t ∈ Fix hV (s - t) := by
      change flow hV (s - t) (γ t) - γ t ∈ latt
      rw [← hγs]
      have : γ s - γ t = j + (n : ℝ) • k := by rw [← hn]; abel
      rw [this]
      exact add_mem_latt hj (zsmul_mem_latt n hk)
    obtain ⟨i, hi⟩ := (hfix _ _).1 hmem
    exact ⟨i, n, hi, hn⟩
  have hδc : ContDiff ℝ 1 δ :=
    (contDiff_cyl k).comp ((contDiff_flow_time hV 0).comp (contDiff_const.mul contDiff_id))
  have hcl : δ 1 = δ 0 := by
    simp only [δ, γ, mul_one, mul_zero, flow_zero, hkA, zero_add]
    rw [cyl_self hk0]
    simp [cyl, cu, cv]
  have hinj : InjOn δ (Ico 0 1) := fun s hs t ht h => by
    obtain ⟨i, n, hi, -⟩ := hret (A * s) (A * t) 0 zero_mem_latt (by simpa using h)
    have hst : s - t = i := by
      have : A * (s - t) = A * i := by linarith
      exact mul_left_cancel₀ hA.ne' this
    have hlt : |(i : ℝ)| < 1 := by
      rw [← hst, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hi0 : i = 0 := by
      have : |i| < 1 := by exact_mod_cast hlt
      have := abs_lt.mp this
      omega
    rw [hi0, Int.cast_zero] at hst
    linarith
  have hac := absolutelyContinuousOnInterval_of_contDiff hδc
  set C₀ := δ '' uIcc 0 1
  have hJ0 : IsJordanCurve C₀ := hac.isJordanCurve_image_uIcc zero_lt_one hcl.symm hinj
  set H₀ := filledHull C₀
  -- `0` lies inside, since the curve winds once around it
  have h0H : (0 : ℂ) ∈ H₀ := by
    by_contra h0
    have hθc : Continuous fun s => 2 * π * cu k (γ (A * s)) := by
      have : Continuous (cu k) := by unfold cu; fun_prop
      exact continuous_const.mul (this.comp ((continuous_flow_time hV 0).comp
        (continuous_const.mul continuous_id)))
    have := lift_sub_eq_zero_of_notMem hδc hcl
      (by rw [← uIcc_of_le (zero_le_one' ℝ)]; exact h0) hθc
      fun s => cyl_polar k _
    simp only [γ, mul_one, mul_zero, flow_zero, hkA, zero_add] at this
    have hN := normSq_ne_zero hk0
    have hu : cu k k = 1 := by rw [cu]; field_simp
    have hu0 : cu k 0 = 0 := by simp [cu]
    rw [hu, hu0] at this
    linarith [Real.pi_pos]
  -- the rotation induced by `k'`
  set ω := cyl k k'
  have hω : ‖ω‖ = 1 := by
    have hkk : k' = (m : ℝ)⁻¹ • k := by rw [hm, smul_smul, inv_mul_cancel₀ hm0, one_smul]
    have hv : cv k k' = 0 := by
      rw [hkk, cv]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [norm_cyl, hv]
    simp
  have hω0 : ω ≠ 0 := cyl_ne_zero k k'
  have hωm : ω ^ m.natAbs = 1 := by
    have h1 : ω ^ m = 1 := by rw [← cyl_zsmul, ← hm, cyl_self hk0]
    rcases Int.natAbs_eq m with h | h
    · rw [h] at h1; exact_mod_cast h1
    · rw [h, zpow_neg, inv_eq_one] at h1; exact_mod_cast h1
  set f : ℂ → ℂ := (ω * ·)
  set C₁ := f '' C₀
  -- the two curves are disjoint
  have hdisj : Disjoint C₀ C₁ := by
    rw [Set.disjoint_left]
    rintro z ⟨s, hs, rfl⟩ ⟨w, ⟨t, ht, rfl⟩, hw⟩
    have h : cyl k (γ (A * s)) = cyl k (γ (A * t) + k') := by
      rw [cyl_add]; simp only [f, δ] at hw; rw [← hw, mul_comm]
    obtain ⟨i, n, hi, hn⟩ := hret _ _ k' hk' h
    have hγi : γ (A * s) = γ (A * t) + (i : ℝ) • k := by
      rw [hγs (A * s) (A * t), hi, flow_int_mul hV hkA]
    rw [hγi] at hn
    have h2 : k' = ((i : ℝ) - n) • k := by
      rw [sub_smul]; rw [← hn]; abel
    have hk'eq : k' = (((i - n : ℤ) * m : ℤ) : ℝ) • k' := by
      conv_lhs => rw [h2, hm, smul_smul]
      push_cast
      rfl
    have h1 : ((((i - n : ℤ) * m : ℤ) : ℝ) - 1) • k' = 0 := by
      rw [sub_smul, one_smul, ← hk'eq, sub_self]
    rcases smul_eq_zero.mp h1 with h | h
    · have : (i - n) * m = 1 := by exact_mod_cast sub_eq_zero.mp h
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' this with ⟨-, h⟩ | ⟨-, h⟩
      · exact hm1 (Or.inl h)
      · exact hm1 (Or.inr h)
    · exact hk'0 h
  -- the filled hulls are nested
  have hH₁ : filledHull C₁ = f '' H₀ := filledHull_mul hω C₀
  have hC₀c : IsClosed C₀ := hJ0.isCompact.isClosed
  have hH₀b : Bornology.IsBounded H₀ := isBounded_filledHull.mpr hJ0.isCompact.isBounded
  have hJ1 : IsJordanCurve C₁ := hJ0.image_homeomorph (Homeomorph.mulLeft₀ ω hω0)
  have hnest : f '' H₀ ⊆ H₀ ∨ H₀ ⊆ f '' H₀ := by
    have hC₁c : IsPreconnected C₁ := hJ1.isPathConnected.isConnected.isPreconnected
    have hcover : C₁ ⊆ (H₀ \ C₀) ∪ H₀ᶜ := fun z hz => by
      by_cases hzH : z ∈ H₀
      · exact Or.inl ⟨hzH, Set.disjoint_right.mp hdisj hz⟩
      · exact Or.inr hzH
    rcases hC₁c.subset_or_subset (hC₀c.isOpen_filledHull_sdiff)
        (hC₀c.isClosed_filledHull.isOpen_compl)
        (by rw [Set.disjoint_iff]; rintro z ⟨⟨h1, -⟩, h2⟩; exact h2 h1) hcover with h | h
    · -- the rotated curve lies inside
      left
      rw [← hH₁]
      intro x hx
      by_contra hxH
      have hxC₀ : x ∉ C₀ := fun h' => hxH (subset_filledHull h')
      have hcomp : connectedComponentIn C₀ᶜ x = H₀ᶜ := by
        rcases hJ0.connectedComponentIn_eq_filledHull_sdiff_or_compl hxC₀ with h' | h'
        · exact absurd (h' ▸ mem_connectedComponentIn hxC₀ : x ∈ H₀ \ C₀).1 hxH
        · exact h'
      have hxC₁ : x ∉ C₁ := fun h' => hxH (h h').1
      have hsub : H₀ᶜ ⊆ connectedComponentIn C₁ᶜ x := by
        rw [← hcomp]
        refine (isPreconnected_connectedComponentIn).subset_connectedComponentIn
          (mem_connectedComponentIn hxC₀) fun y hy hyC => ?_
        rw [hcomp] at hy
        exact hy (h hyC).1
      have hb : Bornology.IsBounded (H₀ᶜ) := (mem_filledHull_iff.mp hx).subset hsub
      have : Bornology.IsBounded (univ : Set ℂ) := by
        rw [← union_compl_self H₀]; exact hH₀b.union hb
      exact NormedSpace.unbounded_univ ℝ ℂ this
    · -- the rotated curve lies outside
      right
      rw [← hH₁]
      have hH₀c : IsPreconnected H₀ := by
        have := hJ0.isConnected_filledHull_sdiff.isPreconnected.closure
        rwa [hJ0.closure_filledHull_sdiff] at this
      refine hH₀c.subset_filledHull (Set.disjoint_right.mpr fun z hz hzH => h hz hzH)
        ⟨0, h0H, ?_⟩
      rw [hH₁]
      exact ⟨0, h0H, mul_zero ω⟩
  -- iterate the rotation
  have hiter : ∀ (g : ℂ) (hg : g ^ m.natAbs = 1), (g * ·) '' H₀ ⊆ H₀ → (g * ·) '' H₀ = H₀ := by
    intro g hg hsub
    have hpow : ∀ j : ℕ, (g ^ j * ·) '' H₀ ⊆ H₀ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rintro z ⟨y, hy, rfl⟩
        change g ^ (j + 1) * y ∈ H₀
        rw [pow_succ, mul_assoc]
        exact ih ⟨g * y, hsub ⟨y, hy, rfl⟩, rfl⟩
    refine Subset.antisymm hsub fun z hz => ?_
    have hm1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr (by exact_mod_cast hm0)
    refine ⟨g ^ (m.natAbs - 1) * z, hpow _ ⟨z, hz, rfl⟩, ?_⟩
    change g * (g ^ (m.natAbs - 1) * z) = z
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm1, hg, one_mul]
  have hfix0 : f '' H₀ = H₀ := by
    rcases hnest with h | h
    · exact hiter ω hωm h
    · have hinv : (ω⁻¹ * ·) '' H₀ ⊆ H₀ := by
        rintro z ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := h hy
        simp only [f, ← mul_assoc, inv_mul_cancel₀ hω0, one_mul]
        exact hx
      have h2 := hiter ω⁻¹ (by rw [inv_pow, hωm, inv_one]) hinv
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [← h2] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        simp only [f, ← mul_assoc, mul_inv_cancel₀ hω0, one_mul]
        exact hx
      · intro hz
        exact h hz
  -- the frontier is fixed, so the curve is
  have hfr : C₁ = C₀ := by
    have e := (Homeomorph.mulLeft₀ ω hω0).image_frontier H₀
    change f '' frontier H₀ = frontier (f '' H₀) at e
    have hfH : frontier H₀ = C₀ := hJ0.frontier_filledHull
    rw [hfix0, hfH] at e
    exact e
  obtain ⟨z, hz⟩ := hJ0.nonempty
  exact Set.disjoint_left.mp hdisj hz (hfr ▸ hz)

end Flow

end PlasmaLean.Fields.TorusFlow
