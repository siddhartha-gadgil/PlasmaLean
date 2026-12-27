/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollisionWindow

/-! # Enclosing the Bosch cross section and incident speed at distinct energies -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

/-- The mixed denominator is positive whenever its two nonnegative arguments differ
by at most 0.1 in the unfavorable direction. This includes every widened panel.
The cubic lower bound comes from the tangent at 44. -/
theorem denominator_pos {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (h : y ≤ x+0.1) :
    0 < Bosch.denominator x y := by
  have t := mul_nonneg (mul_nonneg p (sq_nonneg (x-44)))
    (show 0 ≤ x+88 by linarith only [p])
  unfold Bosch.denominator
  linarith only [pow_le_pow_left₀ q h 2,t,p,sq_nonneg x,pow_nonneg p 3]

/-- The factor depending on E alone in the Bosch law, before the relative gate.
Multiplying by the lab flux in m/s gives units of 10⁻²² cubic metres per second. -/
def sigma (c E : ℝ) :=
  Bosch.numerator c E * exp (-Bosch.gamow E) / (10^9*E*Bosch.denominator E E)

/-- Keep the speed argument z, numerator argument x and denominator argument y
independent. The negative quadratic denominator term uses x. -/
def block (c u x y z : ℝ) :=
  Bosch.numerator c x * exp (-Bosch.gamow x) * Bosch.speed u z /
    (10^9*y*Bosch.denominator y x)

/-- Corner sample on the widened panel with the speed evaluated at x. -/
def sample (c u x y : ℝ) := block c u x y x

/-- The diagonal block agrees with the original Bosch kernel. -/
theorem diagonal (c u x : ℝ) : block c u x x x = Bosch.raw c u x := rfl

/-- The same cross section also applies when the comparison speed is evaluated
at a separate energy. -/
theorem mixed (c u x z : ℝ) : sigma c x * Bosch.speed u z = block c u x x z := by
  rw [sigma,block,div_mul_eq_mul_div]

/-- The squared corner sample uses the original algebraic prefactor. Future
integer endpoint certificates may thus clear the speed square root directly. -/
theorem sample_sq {u x : ℝ} (c y : ℝ) (hu : 0 < u) (hx : 0 ≤ x) :
    sample c u x y ^ 2 = Bosch.prefK c u x y * exp (-Bosch.gamow x)^2 := by
  rw [sample,block,div_pow,mul_pow,mul_pow,Bosch.speed,Real.sq_sqrt (by positivity)]
  unfold Bosch.prefK
  ring

/-- The cross section has nonnegative sign on positive energies. -/
theorem sigma_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x) : 0 ≤ sigma c x := by
  have d := denominator_pos hx.le hx.le (by linarith)
  unfold sigma Bosch.numerator
  positivity

/-- Positivity for a sample used by either endpoint comparison. -/
theorem sample_nonneg {c u x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (h : x ≤ y+0.1) : 0 ≤ sample c u x y := by
  have d := denominator_pos hy.le hx.le h
  unfold sample block Bosch.numerator Bosch.speed
  positivity

/-- The Bosch interval enclosure allows distinct speed and cross-section arguments.
All coefficient and denominator endpoint choices follow the same monotonicities
as the nonrelativistic enclosure. -/
theorem block_mono {c c' u u' x x' y y' z z' : ℝ} (hc : 0 ≤ c) (hc' : c ≤ c')
    (hu : 0 < u) (hu' : u ≤ u') (hx : 0 < x) (hx' : x ≤ x')
    (hy : 0 < y) (hy' : y ≤ y') (hz : 0 ≤ z) (hz' : z ≤ z') (width : x' ≤ y+0.1) :
    block c u' x y' z ≤ block c' u x' y z' := by
  have px := hx.trans_le hx'
  have py := hy.trans_le hy'
  have pc := hc.trans hc'
  have pz := hz.trans hz'
  have d := denominator_pos hy.le px.le width
  have dk := Bosch.den_mono hy.le hy' hx.le hx'
  have n := Bosch.nom_mono hc hc' hx.le hx'
  have s : 0 ≤ Bosch.numerator c x := by unfold Bosch.numerator; positivity
  have r := s.trans n
  have g : exp (-Bosch.gamow x) ≤ exp (-Bosch.gamow x') := by
    exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by norm_num)
      (Real.sqrt_pos.mpr hx) (Real.sqrt_le_sqrt hx')))
  have v : Bosch.speed u' z ≤ Bosch.speed u z' := by
    unfold Bosch.speed
    apply Real.sqrt_le_sqrt
    gcongr
  have t : 0 ≤ Bosch.speed u z' := Real.sqrt_nonneg _
  have a : 0 ≤ Bosch.speed u' z := Real.sqrt_nonneg _
  unfold block
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · gcongr
  · exact mul_le_mul (mul_le_mul_of_nonneg_left hy' (by norm_num)) dk d.le (by positivity)

/-- Both arguments anywhere in the widened interval, with the actual reduced mass
and any allowed numerator coefficient. -/
theorem sample_bounds {a b E Z c u : ℝ} (pa : 0 < a) (width : b ≤ a+0.1)
    (c0 : c ∈ Icc 52000 52002) (mass : u ∈ Icc 2001 2005)
    (x : E ∈ Icc a b) (z : Z ∈ Icc a b) :
    sigma c E * Bosch.speed u Z ∈ Icc (sample 52000 2005 a b) (sample 52002 2001 b a) := by
  have p := pa.trans_le x.1
  rw [mixed]
  exact ⟨block_mono (by norm_num) c0.1 (by linarith only [mass.1]) mass.2 pa x.1 p x.2
      pa.le z.1 (by linarith only [x.2,width,x.1]),
    block_mono (by linarith only [c0.1]) c0.2 (by norm_num) mass.1 p x.2 pa x.1
      (pa.le.trans z.1) z.2 width⟩

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
