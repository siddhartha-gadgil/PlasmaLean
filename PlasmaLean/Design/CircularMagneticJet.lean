/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularFullTurn
public import PlasmaLean.Design.CircularQuarticForce
public import PlasmaLean.Design.CircularJet
public import PlasmaLean.Design.CircularOffset
public import PlasmaLean.Theory.Circular.CubicLimit
public import PlasmaLean.Theory.Circular.MagneticPairing
public import PlasmaLean.Theory.Circular.MagneticAverage
public import PlasmaLean.Theory.Circular.Pairing

/-! # The cubic change of a magnetic return measured on an actual solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p q : Poly}

def third (q : Poly) (V : ℝ → Euclid3) (t : ℝ) :=
  (1/6:ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ (PolynomialField.field q))) (circle t)
    (V t) (V t) (V t)

theorem third_cont (q : Poly) {V : ℝ → Euclid3} (hv : Continuous V) :
    Continuous (third q V) := by
  have c : Continuous circle := by unfold circle; fun_prop
  have h : ContDiff ℝ 2 (fderiv ℝ (PolynomialField.field q)) :=
    (PolynomialField.smooth_three q).fderiv_right (by norm_num)
  have j : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (PolynomialField.field q))) :=
    h.fderiv_right (by norm_num)
  exact (continuous_const (y := (1/6:ℝ))).smul
    (((j.continuous_fderiv one_ne_zero).comp c).clm_apply hv |>.clm_apply hv |>.clm_apply hv)

def pairing (x y : ℝ) (z : Plane) :=
  Y 3 (5/2) omega x y (2*π) * z.1 - X 3 (5/2) omega x y (2*π) * z.2

def change (g : Flow p (2*π)) (f : Flow q (2*π)) (x y e : ℝ) :=
  pairing x y ((e^3)⁻¹ • (f.ray x y e (2*π) - g.ray x y e (2*π)))

/-- The cubic displacement exists as a vector, and its pairing with the
linearized orbit is the explicit magnetic average. -/
theorem cubic_response_pairing (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (k : ℝ) (b : Program) (f : Flow (p + Control.tail k b) (2*π)) (x y : ℝ) :
    ∃ w : Plane, Tendsto (fun e => (e^3)⁻¹ • (f.ray x y e (2*π) - g.ray x y e (2*π)))
      (𝓝[≠] 0) (𝓝 w) ∧ pairing x y w =
      4*k*∫ t in (0:ℝ)..2*π, realFourth (Rotation.u 3 (5/2) omega x y t)
        (Rotation.v 3 (5/2) omega x y t) := by
  let V := fun t => offset (displacement x y t) t
  let B := third (Control.tail k b) V
  have cv : Continuous V := offset_cont hh hp x y
  have cb : Continuous B := third_cont _ cv
  have eq (t : ℝ) : angular t (B t) = 0 ∧
      (Axis.radial t (B t),B t 2) = quarticForce k x y t := tail_force k b x y t
  have cc : Continuous circle := by unfold circle; fun_prop
  have li := FlowVariation.cubic_limit (X := fun e t => offset (g.ray x y e t) t)
    (smooth_three (Control.tail k b)) cc (isCompact_Icc (a := -(2*π)) (b := 2*π))
    (fun t _ => (tail_zero k b t).1) (fun t _ => (tail_zero k b t).2)
    (fun t _ => tail_second_zero k b t) cv.continuousOn (g.offset_limit x y)
  have ih := harmonic_add hh (tail_harmonic k b)
  have iq := preserve hp (higher_add (high_fourth k) (high_addition 4 (by norm_num) b))
  let P := fun t => Axis.radial t (B t) / √(2-cos t)
  let Q := fun t => B t 2 / √(2-cos t)
  have hn (t : ℝ) : √(2-cos t) ≠ 0 := (Real.sqrt_pos.2 (by linarith [cos_le_one t])).ne'
  have cp : Continuous P := by unfold P Axis.radial; fun_prop (disch := exact hn _)
  have cq : Continuous Q := by unfold Q; fun_prop (disch := exact hn _)
  obtain ⟨U,W,hu,hw,h⟩ := driven_exists cp cq
  have rt := g.full_turn f hh hp ih iq x y cb.continuousOn (fun t => (eq t).1)
    (by
      intro δ hd
      filter_upwards [li δ hd] with e he t ht
      rw [field_sum]
      simp only [position_offset]
      exact he t ht) h hu hw
  refine ⟨physicalDriven U W (2*π),rt,?_⟩
  unfold pairing physicalDriven
  norm_num [Real.cos_two_pi]
  rw [magnetic_pairing x y h cp cq hu hw, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [P,Q]
  rw [(Prod.mk.inj (eq t).2).1,(Prod.mk.inj (eq t).2).2]
  exact quartic_wedge k x y t

/-- The full cubic displacement, before taking the magnetic pairing. -/
theorem cubic_response (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (k : ℝ) (b : Program) (f : Flow (p + Control.tail k b) (2*π)) (x y : ℝ) :
    ∃ w : Plane, Tendsto (fun e => (e^3)⁻¹ • (f.ray x y e (2*π) - g.ray x y e (2*π)))
      (𝓝[≠] 0) (𝓝 w) := by
  obtain ⟨w,lim,_⟩ := g.cubic_response_pairing hh hp k b f x y
  exact ⟨w,lim⟩

theorem magnetic_change (g : Flow p (2*π)) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (k : ℝ) (b : Program) (f : Flow (p + Control.tail k b) (2*π)) (x y : ℝ) :
    Tendsto (g.change f x y) (𝓝[≠] 0)
      (𝓝 (4*k*∫ t in (0:ℝ)..2*π, realFourth (Rotation.u 3 (5/2) omega x y t)
        (Rotation.v 3 (5/2) omega x y t))) := by
  obtain ⟨w,rt,val⟩ := g.cubic_response_pairing hh hp k b f x y
  have ct : Continuous (pairing x y) := by unfold pairing; fun_prop
  rw [← val]
  exact (ct.tendsto _).comp rt

end PlasmaLean.Circular.Construction.Flow
