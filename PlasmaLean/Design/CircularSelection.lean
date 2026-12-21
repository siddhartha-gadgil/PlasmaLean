/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularAbsolute
public import PlasmaLean.Design.CircularPolarShift
public import PlasmaLean.Design.CircularPolarOrbit
public import PlasmaLean.Design.CircularQuadratic
public import PlasmaLean.Theory.Circular.PolarAction

/-! # Absolute quadratic selection for all fixed launch directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology
variable {p : Poly} {θ : ℝ}

namespace Flow

private theorem coeff_quad (F : ℝ × Plane → ℝ)
    {W : Plane → ℝ → Plane} (t : ℝ) (hw : Polar.Quad (fun z => W z t)) :
    Polar.Quad (fun z => coeff F z.1 z.2 (W z) t) := by
  let F₀ := fun w : ℝ × Plane => F w - F (w.1,0)
  exact (((polar_displacement t).pair_zero.diag (fderiv ℝ (fderiv ℝ F₀) (t,0))).smul
    (1/2:ℝ)).add (hw.pair_zero.map (fderiv ℝ F (t,0)))

/-- One quadratic form gives the second coefficient for every direction. -/
theorem quadratic_seed (g : Flow p π) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (ht : θ ∈ Ioo 0 π) (hz : response 3 (5/2) omega 2 θ 1 0 = 0) :
    ∃ Q : Plane → ℝ, Polar.Quad Q ∧ ∀ z : Plane,
      Tendsto (fun e => (g.action θ z.1 z.2 e - g.action θ z.1 z.2 0) / e^2)
        (𝓝[≠] 0) (𝓝 (Q z)) := by
  obtain ⟨W,dw,qw⟩ := polar_orbit hh hp
  have h (z : Plane) := g.absolute_limit hh hp ht hz z.1 z.2 (W z) (dw z).1 (dw z).2
  refine ⟨fun z => actionCoeff p θ z (W z),?_,fun z => (h z).2.2.2.2.2⟩
  apply Polar.quad_action ht (U := linL θ) (R := linR θ)
    (c := fun z => quadL p θ z (W z)) (D := fun z => quadG p θ z (W z))
    (fun t _ => (radial_lin t).add (deriv_shift_lin θ t)) (fun t _ => ratio_lin θ t)
    _ _ (fun z => (h z).1.continuousOn) (fun z => (h z).2.1)
    (fun z => (h z).2.2.1.continuousOn) (fun z => (h z).2.2.2.1.continuousOn)
  · intro t _
    exact ((coeff_quad (arcAt p) t (qw t)).add
      ((deriv_radial_lin t).mul (shift_lin θ t))).add
      ((radial_lin t).mul (deriv_shift_lin θ t))
  · intro t _
    exact ((coeff_quad (magAt p) t (qw t)).neg.add
      ((deriv_gapSlope_lin t).mul (shift_lin θ t))).add
      (((shift_lin θ t).sq.const_mul (-cos t)).div_const 2)

theorem same_axis {q : Poly} (g : Flow p π) (f : Flow q π)
    (hp : Seed.Fits p) (iq : Seed.Fits q) (θ x y : ℝ) :
    f.action θ x y 0 = g.action θ x y 0 := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith [pi_pos] : -π ≤ π)] at ht
  simp only [(g.base hp x y t ht).1,(g.base hp x y t ht).2,
    (f.base iq x y t ht).1,(f.base iq x y t ht).2]

end Flow

private theorem pullback {Q : Plane → ℝ} (hq : Polar.Quad Q) (s : ℝ) :
    ∃ B : Control.Quad, ∀ x y, Q (Control.launch s x y) = form B x y := by
  let R := fun x y => Q (Control.launch s x y)
  refine ⟨(R 1 0,(R 1 1-R 1 0-R 0 1)/2,R 0 1),?_⟩
  intro x y
  unfold R form
  rw [hq (Control.launch s x y),hq (Control.launch s 1 0),hq (Control.launch s 0 1),
    hq (Control.launch s 1 1)]
  simp only [Control.launch,smul_eq_mul]
  ring


/-- A single harmonic polynomial realizes the absolute coefficient
−(x²+y²) of the actual action in a bijective launch frame. The launch
threshold in the strict inequality may depend on direction. -/
theorem negative_action :
    ∃ θ ∈ Ioo 0 π, ∃ s ∈ Ioo (-θ) θ,
      response 3 (5/2) omega 2 θ 1 0 = 0 ∧
      Function.Bijective (fun z : Plane => Control.launch s z.1 z.2) ∧
      ∀ (p : Poly), IsHarmonic p → Seed.Fits p →
      ∀ (mag : Program → ℝ) (bounce : Program → ℝ → ℝ),
      ∃ (a : Program) (k : ℝ) (b : Program),
      let q := assemble p a k b
      IsHarmonic q ∧ Seed.Fits q ∧ VacuumField domain (target q) ∧
      (k = 0 ∨ k = 1) ∧ mag a + k * magneticSlope (5/2) omega ≠ 0 ∧
      bounce a k + quartic θ s b = 1 ∧
      ∃ f : Flow q π, ∀ x y : ℝ,
        let u := Control.launch s x y
        let A := f.action θ u.1 u.2
        HasDerivAt A 0 0 ∧
        Tendsto (fun e => (A e - A 0) / e^2) (𝓝[≠] 0) (𝓝 (-(x^2+y^2))) ∧
        ((x ≠ 0 ∨ y ≠ 0) → ∀ᶠ e in 𝓝[≠] (0:ℝ), A e < A 0) ∧
        ∀ᶠ e in 𝓝 (0:ℝ), ∃ l r, f.Mirrors θ u.1 u.2 e l r ∧
          A e = ∫ t in l..r, f.length u.1 u.2 e t * √(2-cos θ-f.strength u.1 u.2 e t) := by
  obtain ⟨θ,ht,s,hs,hz,_,sel⟩ := select_programs
  refine ⟨θ,ht,s,hs,hz,launch_bijective s,?_⟩
  intro p hh hp mag bounce
  obtain ⟨g⟩ := flow_exists hh hp pi_pos.le
  obtain ⟨Q,hq,lim⟩ := g.quadratic_seed hh hp ht hz
  obtain ⟨B,hB⟩ := pullback hq s
  obtain ⟨a,k,b,eq,hk,hm,hb⟩ := sel B mag bounce
  obtain ⟨ih,iq,hv⟩ := field_and_seed hh hp a k b
  obtain ⟨f⟩ := flow_exists ih iq pi_pos.le
  refine ⟨a,k,b,ih,iq,hv,hk,hm,hb,f,?_⟩
  intro x y
  let u := Control.launch s x y
  have sum : form (quadratic θ s a) x y + Q u = -(x^2+y^2) := by
    rw [hB x y]
    calc
      _ = form (B + quadratic θ s a) x y := by simp [form]; ring
      _ = _ := by rw [eq]; simp [form]; ring
  have d : Tendsto (fun e => (f.action θ u.1 u.2 e - f.action θ u.1 u.2 0) / e^2)
      (𝓝[≠] 0) (𝓝 (-(x^2+y^2))) := by
    rw [← sum]
    apply ((g.quadratic_change hh hp ht hz a k b f s x y).add (lim u)).congr'
    filter_upwards with e
    rw [g.same_axis f hp iq θ u.1 u.2]
    unfold u
    ring
  refine ⟨?_,d,?_,f.mirrors ih iq ht u.1 u.2⟩
  · simpa only [all_directions ht hz u.1 u.2] using f.action_deriv ih iq ht u.1 u.2
  · intro h
    have neg : -(x^2+y^2) < 0 := by
      apply neg_lt_zero.mpr
      rcases h with h|h <;> positivity
    filter_upwards [d.eventually (gt_mem_nhds neg),self_mem_nhdsWithin] with e he hn
    have b := (div_lt_iff₀ (sq_pos_of_ne_zero (show e ≠ 0 from hn))).mp he
    rw [zero_mul] at b
    exact sub_neg.mp b

end PlasmaLean.Circular.Construction
