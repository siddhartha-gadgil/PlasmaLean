/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularRaw
public import PlasmaLean.Theory.Circular.ShiftExpansion
public import PlasmaLean.Theory.Circular.AbsoluteAction
public import PlasmaLean.Design.CircularAlignedProfiles

/-! # Absolute directional second-order coefficient of the circular action -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory
open scoped Topology

variable {p : Poly} {θ : ℝ}

def linL (θ : ℝ) (z : Plane) (t : ℝ) :=
  Linear.R z.1 z.2 t + deriv (Align.shift θ (gapSlope z.1 z.2)) t

def linR (θ : ℝ) (z : Plane) := Align.ratio θ (gapSlope z.1 z.2)

def quadL (p : Poly) (θ : ℝ) (z : Plane) (W : ℝ → Plane) (t : ℝ) :=
  let d := Align.shift θ (gapSlope z.1 z.2)
  coeff (arcAt p) z.1 z.2 W t + deriv (Linear.R z.1 z.2) t*d t + Linear.R z.1 z.2 t*deriv d t

def quadG (p : Poly) (θ : ℝ) (z : Plane) (W : ℝ → Plane) (t : ℝ) :=
  let S := gapSlope z.1 z.2
  let d := Align.shift θ S
  (-coeff (magAt p) z.1 z.2 W t) + deriv S t*d t + (-cos t)*(d t)^2/2

def actionCoeff (p : Poly) (θ : ℝ) (z : Plane) (W : ℝ → Plane) :=
  let U := linL θ z
  let R := linR θ z
  (∫ t in -π..π, √(cos t-cos θ)*(U t*R t/2-(R t)^2/8)) -
    (∫ t in -θ..θ, (-quadL p θ z W t) * √(cos t - cos θ) +
      (-quadG p θ z W t) / (2 * √(cos t - cos θ)))

/-- Every direction has a finite second-order action coefficient. The
statement does not assert uniformity as the direction varies. -/
theorem absolute_limit (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (ht : θ ∈ Ioo 0 π) (hz : response 3 (5/2) omega 2 θ 1 0 = 0) (x y : ℝ)
    (W : ℝ → Plane) (h0 : W 0 = 0) (dw : ∀ t, HasDerivAt W
      (fderiv ℝ (Function.uncurry (speed p)) (t,0) (0,W t) + forcing p x y t) t) :
    Continuous (linL θ (x,y)) ∧ ContinuousOn (linR θ (x,y)) (Icc (-π) π) ∧
    Continuous (quadL p θ (x,y) W) ∧ Continuous (quadG p θ (x,y) W) ∧
    ((∫ t in -π..π, √(cos t-cos θ)*(linL θ (x,y) t+linR θ (x,y) t/2)) = 0) ∧
    Tendsto (fun e => (g.action θ x y e - g.action θ x y 0) / e^2)
      (𝓝[≠] 0) (𝓝 (actionCoeff p θ (x,y) W)) := by
  let S := gapSlope x y
  let d := Align.shift θ S
  let φ := fun e t => t+e*d t
  let L := fun e t => g.length x y e (φ e t)*(1+e*deriv d t)
  let G := fun e t => g.gap θ x y e (φ e t)
  let R := Align.ratio θ S
  let U := fun t => Linear.R x y t + deriv d t
  have hd : ContDiff ℝ 2 d := Align.smooth θ S 2
  have hdc := hd.continuous_deriv (by norm_num)
  have cr := radial_regular x y
  have cs := gapSlope_regular x y
  have cu : Continuous U := cr.continuous.add hdc
  obtain ⟨hr,fac⟩ := Align.factor ht S (cs.differentiable one_ne_zero)
  have hm := Align.maps θ S
  let a := coeff (arcAt p) x y W
  let b := fun t => -coeff (magAt p) x y W t
  obtain ⟨⟨ca,ha⟩,⟨cb,hb⟩⟩ := g.raw_profiles hh hp θ x y W h0 dw
  let c := fun t => a t+deriv (Linear.R x y) t*d t
  let D := fun t => b t+deriv S t*d t+(-cos t)*(d t)^2/2
  have cc : Continuous c := ca.add ((cr.continuous_deriv le_rfl).mul hd.continuous)
  have cd : Continuous D := (cb.add ((cs.continuous_deriv le_rfl).mul hd.continuous)).add
    ((continuous_cos.neg.mul (hd.continuous.pow 2)).div_const 2)
  have lc : Expands (fun e t => g.length x y e (φ e t)) (fun _ => 1) (Linear.R x y) c := by
    intro δ hδ
    have u := Align.expand (h := fun _ => 1) (A := g.length x y)
      contDiff_const cr ca.continuousOn hd.continuous.continuousOn hm ha δ hδ
    simpa [c,φ] using u
  have gc : Expands G (fun t => cos t-cos θ) (fun t => (cos t-cos θ)*R t) D := by
    intro δ hδ
    let h := fun t => cos t-cos θ
    have dh : deriv h = fun t => -sin t :=
      funext fun t => ((hasDerivAt_cos t).sub_const (cos θ)).deriv
    have dhh : deriv (deriv h) = fun t => -cos t := by
      rw [dh]
      exact funext fun t => (hasDerivAt_sin t).neg.deriv
    have v := Align.expand (h := h) (A := g.gap θ x y) (by unfold h; fun_prop)
      cs cb.continuousOn hd.continuous.continuousOn hm hb δ hδ
    filter_upwards [v] with e he t ht'
    have n := he t ht'
    rw [dhh,dh,neg_mul,← sub_eq_add_neg,fac t ht'] at n
    exact n
  have near (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ e in 𝓝 (0:ℝ), ∀ t ∈ Icc (-π) π,
      |G e t - (cos t - cos θ)| < δ ∧ ∃ v, HasDerivAt (G e) v t ∧ |v + sin t| < δ := by
    filter_upwards [Align.near_axis hd hm (g.near_axis hh hp x y) δ hδ] with e he t ht'
    obtain ⟨z,v,dv,l⟩ := he t ht'
    refine ⟨?_, -v,dv.const_sub _,?_⟩
    · change |2-cos θ-g.strength x y e (φ e t)-(cos t-cos θ)| < δ
      rw [show 2-cos θ-g.strength x y e (φ e t)-(cos t-cos θ) =
        -(g.strength x y e (φ e t)-(2-cos t)) by ring,abs_neg]
      exact z
    · rw [show -v + sin t = -(v-sin t) by ring,abs_neg]
      exact l
  obtain ⟨_,_,reg⟩ := g.regular hh hp x y
  have cont : ∀ᶠ e in 𝓝 (0:ℝ), ContinuousOn (L e) (Icc (-π) π) ∧
      ContinuousOn (G e) (Icc (-π) π) := by
    filter_upwards [hm,reg] with e hφ he
    have cp : Continuous (φ e) := continuous_id.add (continuous_const.mul hd.continuous)
    exact ⟨(he.2.1.comp cp.continuousOn hφ).mul
      (continuous_const.add (continuous_const.mul hdc)).continuousOn,
      continuousOn_const.sub (he.1.comp cp.continuousOn hφ)⟩
  have eq : (fun e => ∫ t in -π..π, L e t * √(G e t)) =ᶠ[𝓝 0] g.action θ x y := by
    filter_upwards [Align.transport θ S,reg] with e he h
    have v := he (fun t => g.length x y e t * √(g.gap θ x y e t))
      (h.2.1.mul (continuousOn_const.sub h.1).sqrt)
    apply Eq.trans _ v
    apply intervalIntegral.integral_congr
    intro t _
    exact mul_right_comm _ _ _
  have stat : HasDerivAt (g.action θ x y) 0 0 := by
    simpa only [all_directions ht hz x y] using g.action_deriv hh hp ht x y
  obtain ⟨M,K,P⟩ := aligned_profiles ht cu.continuousOn hr
    (cc.add (cr.continuous.mul hdc)).continuousOn cd.continuousOn
    (lc.jacobian cc.continuousOn hdc.continuousOn) gc cont near
  have hL (t : ℝ) (h : t ∈ Icc (-π) π) : L 0 t = 1 := by
    simp [L,φ,(g.base hp x y t h).2]
  have hG (t : ℝ) (h : t ∈ Icc (-π) π) : G 0 t = cos t-cos θ := by
    simp [G,φ,gap,(g.base hp x y t h).1]
  have r := Clipped.absolute_action cu.continuousOn hr P
    ((cc.add (cr.continuous.mul hdc)).neg.continuousOn) cd.neg.continuousOn
    hL hG (stat.congr_of_eventuallyEq eq)
  refine ⟨cu,hr,cc.add (cr.continuous.mul hdc),cd,?_,r.congr' ?_⟩
  · exact Clipped.reference_stationary cu.continuousOn hr P
      ((cc.add (cr.continuous.mul hdc)).neg.continuousOn) cd.neg.continuousOn
      hL hG (stat.congr_of_eventuallyEq eq)
  filter_upwards [eq.filter_mono nhdsWithin_le_nhds] with e he
  rw [he,← eq.self_of_nhds]

end PlasmaLean.Circular.Construction.Flow
