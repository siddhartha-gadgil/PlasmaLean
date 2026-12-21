/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularPeak
public import PlasmaLean.Design.CircularPath
public import PlasmaLean.Design.CircularVaryingProfiles
public import PlasmaLean.Theory.Circular.VaryingReference

/-! # The action coefficient along a converging family of directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory
open scoped Topology

variable {p : Poly} {θ : ℝ} {Z : ℝ → Plane} {v : Plane}

private def sh (θ : ℝ) (z : Plane) := Align.shift θ (gapSlope z.1 z.2)
private def φ (θ : ℝ) (Z : ℝ → Plane) (e t : ℝ) := t+e*sh θ (Z e) t
private def L (g : Flow p π) (θ : ℝ) (Z : ℝ → Plane) (e t : ℝ) :=
  g.length (Z e).1 (Z e).2 e (φ θ Z e t)*(1+e*deriv (sh θ (Z e)) t)
private def G (g : Flow p π) (θ : ℝ) (Z : ℝ → Plane) (e t : ℝ) :=
  g.gap θ (Z e).1 (Z e).2 e (φ θ Z e t)
private theorem sc (θ : ℝ) (z : Plane) : ContDiff ℝ 2 (sh θ z) := Align.smooth _ _ _
private theorem sep (θ : ℝ) (z : Plane) : sh θ z (-π) = 0 ∧ sh θ z π = 0 :=
  Align.endpoints _ _
private theorem lu (θ t : ℝ) : Polar.Lin (fun z => linL θ z t) :=
  (radial_lin t).add (deriv_shift_lin θ t)

private theorem path_expansion (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (ht : θ ∈ Ioo 0 π) (hZ : Tendsto Z (𝓝[≠] 0) (𝓝 v))
    (W : ℝ → Plane) (h0 : W 0 = 0) (dw : ∀ t, HasDerivAt W
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W t) + forcing p v.1 v.2 t) t) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(L g θ Z e t-1-e*linL θ (Z e) t)/e^2-quadL p θ v W t| < δ) ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(G g θ Z e t-(cos t-cos θ)-e*((cos t-cos θ)*linR θ (Z e) t))/e^2-quadG p θ v W t| < δ) := by
  have hm := Align.varying_maps hZ (sc θ) (shift_lin θ) (sep θ)
  obtain ⟨ca,ha⟩ := g.varying_observable hh hp v.1 v.2 hZ W h0 dw (arcAt p)
    (fun t => (smooth_two hh hp t).2.2)
  obtain ⟨cb,hb⟩ := g.varying_observable hh hp v.1 v.2 hZ W h0 dw (magAt p)
    (fun t => (smooth_two hh hp t).2.1)
  let a := coeff (arcAt p) v.1 v.2 W
  let b := fun t => -coeff (magAt p) v.1 v.2 W t
  let r := fun z : Plane => Linear.R z.1 z.2
  let S := fun z : Plane => gapSlope z.1 z.2
  have cr (z : Plane) : ContDiff ℝ 1 (r z) := radial_regular _ _
  have cs (z : Plane) : ContDiff ℝ 1 (S z) := gapSlope_regular _ _
  have rawL (δ : ℝ) (hd : 0 < δ) : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(g.length (Z e).1 (Z e).2 e t-1-e*r (Z e) t)/e^2-a t| < δ := by
    filter_upwards [ha δ hd] with e he t hm'
    have h : arcAt p (t,0) = 1 := by
      have u := (g.base hp 0 0 t hm').2
      rw [length,g.ray_zero 0 0 t hm'] at u
      exact u
    have q := he t hm'
    rw [h,((differentials hh hp t).2.2 _).2] at q
    exact q
  let h := fun t => cos t-cos θ
  have rawG (δ : ℝ) (hd : 0 < δ) : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ t ∈ Icc (-π) π,
      |(g.gap θ (Z e).1 (Z e).2 e t-h t-e*S (Z e) t)/e^2-b t| < δ := by
    filter_upwards [hb δ hd] with e he t hm'
    have m : magAt p (t,0) = 2-cos t := by simp [magAt,field,position,axis_strength hp]
    have q := he t hm'
    rw [m,((differentials hh hp t).2.2 _).1] at q
    rw [← abs_neg]
    convert q using 2
    simp only [gap,S,h,b,gapSlope,strength,magAt,ray,displacement,Prod.mk.eta]
    ring
  constructor
  · have cc := ca.add (((cr v).continuous_deriv le_rfl).mul (sc θ v).continuous)
    apply varying_jacobian (A := fun e t => g.length (Z e).1 (Z e).2 e (φ θ Z e t))
      (b := r) (d := fun z => deriv (sh θ z)) hZ (fun z => (cr z).continuous)
      radial_lin (fun z => (sc θ z).continuous_deriv (by norm_num)) (deriv_shift_lin θ)
      cc.continuousOn
    intro δ hd
    have hv := Align.varying_expand (A := fun e => g.length (Z e).1 (Z e).2 e)
      (h := fun _ => 1) hZ (sc θ) (shift_lin θ) contDiff_const cr radial_lin
      ca.continuousOn hm rawL δ hd
    simpa [φ] using hv
  · intro δ hd
    have dh : deriv h = fun t => -sin t := funext fun t => ((hasDerivAt_cos t).sub_const _).deriv
    have dhh : deriv (deriv h) = fun t => -cos t := by
      rw [dh]; exact funext fun t => (hasDerivAt_sin t).neg.deriv
    have hv := Align.varying_expand (A := fun e => g.gap θ (Z e).1 (Z e).2 e)
      (h := h) hZ (sc θ) (shift_lin θ) (by unfold h; fun_prop) cs gapSlope_lin
      cb.neg.continuousOn hm rawG δ hd
    filter_upwards [hv] with e he t hm'
    have q := he t hm'
    have fac := (Align.factor ht (S (Z e)) ((cs (Z e)).differentiable one_ne_zero)).2 t hm'
    change S (Z e) t - sin t * sh θ (Z e) t = _ at fac
    rw [dhh,dh,neg_mul,← sub_eq_add_neg,fac] at q
    exact q


private theorem path_near (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (θ : ℝ) (hZ : Tendsto Z (𝓝[≠] 0) (𝓝 v)) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π, |G g θ Z e t - (cos t - cos θ)| < δ ∧
      ∃ w, HasDerivAt (G g θ Z e) w t ∧ |w + sin t| < δ := by
  have hm := Align.varying_maps hZ (sc θ) (shift_lin θ) (sep θ)
  have hn := Align.varying_near_axis (A := fun e t => ‖field p (t,g.u (e • Z e) t)‖)
    hZ (sc θ) (shift_lin θ) hm
    (fun ε hε => (launch_limit hZ).eventually (g.near_launch hh hp ε hε)) δ hd
  filter_upwards [eventually_nhdsWithin_iff.mp hn] with e he t ht
  have h : |g.strength (Z e).1 (Z e).2 e (φ θ Z e t)-(2-cos t)| < δ ∧
      ∃ w, HasDerivAt (fun s => g.strength (Z e).1 (Z e).2 e (φ θ Z e s)) w t ∧
      |w-sin t| < δ := by
    by_cases en : e = 0
    · subst e
      simpa [φ] using (g.near_axis hh hp (Z 0).1 (Z 0).2 δ hd).self_of_nhds t ht
    · exact he en t ht
  obtain ⟨a,w,b,c⟩ := h
  refine ⟨?_, -w,b.const_sub _,?_⟩
  · unfold G gap
    rw [← abs_neg]
    convert a using 2
    ring
  · rw [show -w+sin t = -(w-sin t) by ring,abs_neg]
    exact c

/-- Directional limits persist for arbitrary paths approaching the given
direction. No continuity of the path away from zero is needed. -/
theorem stable (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (ht : θ ∈ Ioo 0 π) (hz : response 3 (5/2) omega 2 θ 1 0 = 0) : g.StableLimit θ := by
  intro Z v hZ a ha
  obtain ⟨W,dw,_⟩ := polar_orbit hh hp
  have h (z : Plane) := g.absolute_limit hh hp ht hz z.1 z.2 (W z) (dw z).1 (dw z).2
  have hu (z : Plane) : ContinuousOn (linL θ z) (Icc (-π) π) := (h z).1.continuousOn
  have hr (z : Plane) : ContinuousOn (linR θ z) (Icc (-π) π) := (h z).2.1
  have hc := (h v).2.2.1.continuousOn (s := Icc (-π) π)
  have hd := (h v).2.2.2.1.continuousOn (s := Icc (-π) π)
  have hm := Align.varying_maps hZ (sc θ) (shift_lin θ) (sep θ)
  have reg := (launch_limit hZ).eventually (g.path_regular hh hp)
  have cont : ∀ᶠ e in 𝓝[≠] (0:ℝ), ContinuousOn (L g θ Z e) (Icc (-π) π) ∧
      ContinuousOn (G g θ Z e) (Icc (-π) π) := by
    filter_upwards [hm,reg] with e hφ he
    have cp : Continuous (φ θ Z e) := continuous_id.add (continuous_const.mul (sc θ (Z e)).continuous)
    exact ⟨(he.2.comp cp.continuousOn hφ).mul
      (continuous_const.add (continuous_const.mul
        ((sc θ (Z e)).continuous_deriv (by norm_num)))).continuousOn,
      continuousOn_const.sub (he.1.comp cp.continuousOn hφ)⟩
  have eq : (fun e => ∫ t in -π..π, L g θ Z e t * √(G g θ Z e t)) =ᶠ[𝓝[≠] 0]
      fun e => g.action θ (Z e).1 (Z e).2 e := by
    filter_upwards [Align.varying_transport hZ (sc θ) (shift_lin θ) (sep θ),reg] with e he hr'
    have u := he (fun t => g.length (Z e).1 (Z e).2 e t * √(g.gap θ (Z e).1 (Z e).2 e t))
      (hr'.2.mul (continuousOn_const.sub hr'.1).sqrt)
    apply Eq.trans _ u
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_right_comm _ _ _
  have axis : g.action θ v.1 v.2 0 = ∫ t in -π..π, √(cos t-cos θ) := by
    apply intervalIntegral.integral_congr
    intro t ht'
    rw [uIcc_of_le (neg_le_self pi_pos.le)] at ht'
    simp [(g.base hp v.1 v.2 t ht').1,(g.base hp v.1 v.2 t ht').2]
  obtain ⟨hl,hg⟩ := g.path_expansion hh hp ht hZ (W v) (dw v).1 (dw v).2
  obtain ⟨M,K,P⟩ := varying_aligned_profiles ht hu hr (lu θ) (ratio_lin θ) hZ hc hd
    hl hg cont (g.path_near hh hp θ hZ)
  have cmp := P.compare (Clipped.integrable_action_term ht hc.neg hd.neg)
  have ref := Clipped.varying_reference (θ := θ) hr hu (ratio_lin θ) (lu θ) hZ
  rw [tendsto_nhds_unique ha (h v).2.2.2.2.2]
  apply (ref.sub cmp).congr'
  filter_upwards [eq] with e he
  have z := (h (Z e)).2.2.2.2.1
  rw [z,axis,← he]
  ring

end PlasmaLean.Circular.Construction.Flow
