/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularAngular
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The measured angle after a full magnetic turn -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

/-- Dot product after mapping the ellipse to the circle, multiplied by AB. -/
def ellipseDot (A B : ℝ) (x y : Plane) := B/A*x.1*y.1 + A/B*x.2*y.2

/-- The signed angle in the clockwise ellipse parameter. The local branch
is valid when the dot product is positive. -/
def angle (A B : ℝ) (x y : Plane) :=
  arctan ((x.2*y.1-x.1*y.2) / ellipseDot A B x y)

theorem phase_limit {ι : Type*} {l : Filter ι} {r₀ : ι → ℝ}
    (h₀ : Tendsto r₀ l (𝓝[≠] 0)) (A B : ℝ) (X Y : ι → Plane) (v w : Plane)
    (hv : ellipseDot A B v v = 2)
    (hx : Tendsto (fun e => (r₀ e)⁻¹ • X e) l (𝓝 v))
    (hw : Tendsto (fun e => ((r₀ e)^3)⁻¹ • (Y e-X e)) l (𝓝 w)) :
    (∀ᶠ e in l, 0 < ellipseDot A B (X e) (Y e)) ∧
    Tendsto (fun e => angle A B (X e) (Y e) / (r₀ e)^2) l
      (𝓝 ((v.2*w.1-v.1*w.2)/2)) := by
  have hi : Tendsto r₀ l (𝓝 0) := h₀.mono_right nhdsWithin_le_nhds
  have ne : ∀ᶠ e in l, r₀ e ≠ 0 := h₀.eventually self_mem_nhdsWithin
  have hy : Tendsto (fun e => (r₀ e)⁻¹ • Y e) l (𝓝 v) := by
    have h := hx.add ((hi.pow 2).smul hw)
    rw [zero_pow (by norm_num : 2 ≠ 0),zero_smul,add_zero] at h
    apply h.congr'
    filter_upwards [ne] with e he
    change r₀ e ≠ 0 at he
    rw [smul_smul,show (r₀ e)^2 * ((r₀ e)^3)⁻¹ = (r₀ e)⁻¹ by field_simp,← smul_add,add_sub_cancel]
  have c : Continuous (fun z : Plane × Plane => ellipseDot A B z.1 z.2) := by
    unfold ellipseDot; fun_prop
  have hd := (c.tendsto (v,v)).comp (hx.prodMk_nhds hy)
  have hd' : Tendsto (fun e => ellipseDot A B (X e) (Y e) / (r₀ e)^2) l (𝓝 2) := by
    rw [← hv]
    apply hd.congr'
    filter_upwards with e
    simp only [Function.comp_apply,ellipseDot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_mul_inv]
    ring
  have hn := (hx.snd_nhds.mul hw.fst_nhds).sub (hx.fst_nhds.mul hw.snd_nhds)
  let r := fun e => ((X e).2*(Y e).1-(X e).1*(Y e).2) / ellipseDot A B (X e) (Y e)
  have hr : Tendsto (fun e => r e / (r₀ e)^2) l (𝓝 ((v.2*w.1-v.1*w.2)/2)) := by
    apply (hn.div hd' (by norm_num)).congr'
    filter_upwards [ne,hd'.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2))]
      with e he h
    change r₀ e ≠ 0 at he
    have hne := (div_pos_iff_of_pos_right (sq_pos_of_ne_zero he)).mp h
    simp only [r,Pi.div_apply,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
    field_simp
    ring
  have h0 : Tendsto r l (𝓝 0) := by
    have h := hr.mul (hi.pow 2)
    rw [zero_pow (by norm_num : 2 ≠ 0),mul_zero] at h
    apply h.congr'
    filter_upwards [ne] with e he
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (show r₀ e ≠ 0 from he))
  constructor
  · filter_upwards [ne,hd'.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2))]
      with e he h
    exact (div_pos_iff_of_pos_right (sq_pos_of_ne_zero (show r₀ e ≠ 0 from he))).mp h
  have da := hasDerivAt_arctan 0
  have ds := (continuousAt_dslope_same.mpr da.differentiableAt).tendsto.comp h0
  have h := hr.mul ds
  rw [dslope_same,da.deriv] at h
  norm_num at h
  apply h.congr'
  filter_upwards with e
  have ar : r e * dslope arctan 0 (r e) = arctan (r e) := by
    simpa using sub_smul_dslope arctan 0 (r e)
  change r e / (r₀ e)^2 * dslope arctan 0 (r e) = arctan (r e) / (r₀ e)^2
  rw [div_mul_eq_mul_div,ar]

variable {p : Poly}

def chart (Q H : Plane → Plane) (z : Plane) := z + Q z + H z

def prediction (Q H : Plane → Plane) (z : Plane) (e : ℝ) :=
  monodromy (chart Q H (e • z))

def phase (g : Flow p (2*π)) (Q H : Plane → Plane) (A B α e : ℝ) :=
  angle A B (prediction Q H (ellipse A B α) e) (chart Q H (g.turn (ellipse A B α) e))

theorem ellipse_unit (A B : ℝ) (ha : (5/2+3)*B/omega=A)
    (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega) (α : ℝ) :
    ellipseDot A B (monodromy (ellipse A B α)) (monodromy (ellipse A B α)) = 2 := by
  let z := ellipse A B α
  have hw := irrational_omega.ne_zero
  have ab : A*B = 2 := by
    field_simp at ha hb hd
    apply mul_right_cancel₀ (show (5:ℝ) ≠ 0 by norm_num)
    nlinarith [congrArg (fun x : ℝ => x*A) ha,congrArg (fun x : ℝ => x*B) hb]
  have hv : ellipseDot A B (monodromy z) (monodromy z) = 2 := by
    unfold z
    rw [ellipse_shift A B α ha hb]
    have na : A ≠ 0 := by intro hz; simp [hz] at ab
    have nb : B ≠ 0 := by intro hz; simp [hz] at ab
    simp only [ellipseDot,ellipse,ellipseX,ellipseY]
    conv_rhs => rw [← ab]
    field_simp
    rw [add_comm, sin_sq_add_cos_sq]
  exact hv

theorem Normalizes.phase {g : Flow p (2*π)} {Q H C : Plane → Plane}
    (h : g.Normalizes Q H C) (A B : ℝ) (ha : (5/2+3)*B/omega=A)
    (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega) (α : ℝ) :
    let z := ellipse A B α
    (∀ᶠ e in 𝓝[≠] (0:ℝ), 0 < ellipseDot A B (prediction Q H z e) (chart Q H (g.turn z e))) ∧
    Tendsto (fun e => g.phase Q H A B α e / e^2) (𝓝[≠] 0)
      (𝓝 (pairing z.1 z.2 (C z) / 2)) := by
  let z := ellipse A B α
  have hi : Tendsto (fun e : ℝ => e) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx : Tendsto (fun e => e⁻¹ • prediction Q H z e) (𝓝[≠] 0) (𝓝 (monodromy z)) := by
    have t := ((tendsto_const_nhds (x := monodromy z)).add
      (hi.smul (tendsto_const_nhds (x := monodromy (Q z))))).add
      ((hi.pow 2).smul (tendsto_const_nhds (x := monodromy (H z))))
    simp only [zero_pow (by norm_num : 2 ≠ 0),zero_smul,add_zero] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    change e ≠ 0 at he
    simp only [prediction,chart,quadratic_smul h.1,h.2.2.1,monodromy_add,monodromy_smul,
      smul_add,smul_smul,inv_mul_cancel₀ he,one_smul]
    rw [show e⁻¹*e^2 = e by field_simp,show e⁻¹*e^3 = e^2 by field_simp]
  exact phase_limit (r₀ := id) tendsto_id A B _ _ _ _ (ellipse_unit A B ha hb hd α) hx (h.2.2.2 z)

/-- The average of the directional angle coefficients. No exchange of
limit and integral is used. -/
def phaseMean (g : Flow p (2*π)) (Q H : Plane → Plane) (A B : ℝ) :=
  (∫ α in (0:ℝ)..2*π, limUnder (𝓝[≠] (0:ℝ))
    (fun e => g.phase Q H A B α e / e^2)) / (2*π)

theorem HasAngularMean.phaseMean {g : Flow p (2*π)} {A B m : ℝ}
    (hm : g.HasAngularMean A B m) (ha : (5/2+3)*B/omega=A)
    (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    {Q H C : Plane → Plane} (h : g.Normalizes Q H C) (cc : Continuous C) :
    g.phaseMean Q H A B = 2*m := by
  unfold Flow.phaseMean
  simp_rw [((h.phase A B ha hb hd _).2).limUnder_eq]
  rw [← hm.2 Q H C h cc]
  unfold angularMean
  rw [intervalIntegral.integral_div]
  simp only [ellipse]
  ring

/-- At least one actual normalization attains the quantitative lower
bound on the mean signed phase shift per squared launch amplitude. -/
theorem HasAngularMean.phase_bound {g : Flow p (2*π)} {A B m : ℝ}
    (hm : g.HasAngularMean A B m) (ha : (5/2+3)*B/omega=A)
    (hb : (3-5/2)*A/omega=B) (hd : A^2-B^2=4*(5/2)/omega)
    (bound : 150*π/11 ≤ |m|) :
    ∃ Q C, g.Normalizes Q 0 C ∧ Continuous C ∧ 300*π/11 ≤ |g.phaseMean Q 0 A B| := by
  obtain ⟨Q,C,h,cc⟩ := hm.1
  refine ⟨Q,C,h,cc,?_⟩
  rw [hm.phaseMean ha hb hd h cc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end PlasmaLean.Circular.Construction.Flow
