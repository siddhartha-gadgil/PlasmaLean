/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ReactiveFieldSlew
public import PlasmaLean.Theory.Equilibrium.PressureLeafHodge
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-! # Static equilibrium on concentric circular pressure tori

In conformal coordinates on a complete pressure torus, closedness and
co - closedness make the normalized field a bounded entire function.
The radial force equation can then be tested at three physical radii.
-/
public section
noncomputable section
namespace PlasmaLean.Design.ConcentricPressureBand
open Set Complex

/-- The real and imaginary parts encode R times the poloidal field and
minus R times the azimuthal field. The two real surface equations are the
Cauchy–Riemann equations in the lifted conformal chart. -/
theorem leaf_constant (F : ℂ → ℂ) (smooth : Differentiable ℝ F)
    (coclosed : ∀ z, (fderiv ℝ F z I).im = (fderiv ℝ F z 1).re)
    (closed : ∀ z, (fderiv ℝ F z I).re = -(fderiv ℝ F z 1).im)
    (bounded : Bornology.IsBounded (range F)) (z : ℂ) : F z = F 0 := by
  have entire : Differentiable ℂ F := by
    intro x
    apply differentiableAt_complex_iff_differentiableAt_real.mpr
    refine ⟨smooth x, Complex.ext ?_ ?_⟩
    · simpa [smul_eq_mul, Complex.mul_re] using closed x
    · simpa [smul_eq_mul, Complex.mul_im] using coclosed x
  exact entire.apply_eq_apply_of_bounded bounded z 0

/-- Squared magnitude of the two normalized field components. -/
def strength (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

/-- Radial component of magnetic tension minus magnetic pressure gradient,
multiplied by permeability. The cosine of the physical poloidal angle is k. -/
def normalForce (F : ℝ → ℂ) (R₀ r k : ℝ) : ℝ :=
  -(F r).re ^ 2 / (r * (R₀ + r * k) ^ 2) - k * (F r).im ^ 2 / (R₀ + r * k) ^ 3 -
    deriv (fun v => strength (F v) / (2 * (R₀ + v * k) ^ 2)) r

/-- The normalized force multiplied by R³ is affine in R on each leaf. -/
theorem radial_reduction (F : ℝ → ℂ) {R₀ r k S' : ℝ} (hr : 0 < r)
    (hR : 0 < R₀ + r * k) (diff : HasDerivAt (fun v => strength (F v)) S' r) :
    normalForce F R₀ r k * (R₀ + r * k) ^ 3 =
      -(S'/2) * (R₀ + r * k) - (F r).re ^ 2 * R₀ / r := by
  have dR : HasDerivAt (fun v : ℝ => R₀ + v * k) k r := by
    simpa using ((hasDerivAt_id r).mul_const k).const_add R₀
  have denom := (dR.pow 2).const_mul 2
  have hn : (2 : ℝ) * (R₀ + r * k) ^ 2 ≠ 0 := by positivity
  have dq := (diff.div denom hn).deriv
  simp only [Pi.pow_apply] at dq
  change deriv (fun v => strength (F v) / (2 * (R₀ + v * k) ^ 2)) r = _ at dq
  unfold normalForce
  rw [dq]
  dsimp [strength]
  field_simp [ne_of_gt hr, ne_of_gt hR]
  ring

/-- The weighted normal-force equations at the inboard side, top, and
outboard side are incompatible with any nonzero scalar pressure derivative. -/
theorem three_radii {R₀ r q slope intercept : ℝ} (hR : 0 < R₀) (hr : 0 < r)
    (inner : q * (R₀ - r) ^ 3 = slope * (R₀ - r) + intercept)
    (top : q * R₀ ^ 3 = slope * R₀ + intercept)
    (outer : q * (R₀ + r) ^ 3 = slope * (R₀ + r) + intercept) : q = 0 := by
  have vanish : q * (6 * R₀ * r ^ 2) = 0 := by linear_combination inner - 2 * top + outer
  exact (mul_eq_zero.mp vanish).resolve_right (by positivity)

/-- Three normal-force readings of the actual angular field on a regular
open band of round tori. Its lifted coefficients may initially depend on
both angles and the chosen angular point may move with the radial label. -/
theorem no_regular_band (F : ℝ → ℂ → ℂ) (point : ℝ → ℝ → ℂ)
    {R₀ r μ q : ℝ} (hr : 0 < r) (major : r < R₀) (hm : 0 < μ) (active : q ≠ 0)
    (leaves : ∀ᶠ v in nhds r, Differentiable ℝ (F v) ∧
      (∀ z, (fderiv ℝ (F v) z I).im = (fderiv ℝ (F v) z 1).re) ∧
      (∀ z, (fderiv ℝ (F v) z I).re = -(fderiv ℝ (F v) z 1).im) ∧
      Bornology.IsBounded (range (F v)))
    (smooth : DifferentiableAt ℝ (fun v => strength (F v 0)) r)
    (balance : ∀ k ∈ Icc (-1 : ℝ) 1,
      μ * q = normalForce (fun v => F v (point v k)) R₀ r k) : False := by
  let S := fun v => strength (F v 0)
  have flat (k : ℝ) : (fun v => F v (point v k)) =ᶠ[nhds r] fun v => F v 0 := by
    filter_upwards [leaves] with v h
    exact leaf_constant _ h.1 h.2.1 h.2.2.1 h.2.2.2 _
  have test (k : ℝ) (hk : k ∈ Icc (-1 : ℝ) 1) :
      μ * q * (R₀ + r * k) ^ 3 = -(deriv S r / 2) * (R₀ + r * k) - (F r 0).re ^ 2 * R₀ / r := by
    have hpos : 0 < R₀ + r * k := by nlinarith only [major, mul_le_mul_of_nonneg_left hk.1 hr.le]
    have eqS : (fun v => strength (F v (point v k))) =ᶠ[nhds r] S :=
      (flat k).mono fun _ h => congrArg strength h
    have diff : HasDerivAt (fun v => strength (F v (point v k))) (deriv S r) r :=
      smooth.hasDerivAt.congr_of_eventuallyEq eqS
    rw [balance k hk, radial_reduction _ hr hpos diff, (flat k).eq_of_nhds]
  have innerSide := test (-1) (by constructor <;> norm_num)
  have h₀ := test 0 (by constructor <;> norm_num)
  have outerSide := test 1 (by constructor <;> norm_num)
  simp only [mul_neg_one, mul_zero, mul_one, add_zero, ← sub_eq_add_neg] at innerSide h₀ outerSide
  exact (mul_ne_zero hm.ne' active) (three_radii (hr.trans major) hr innerSide h₀ outerSide)

/-- Endpoint derivatives on the original taper cannot all vanish even if the
loading fraction between the two plateaus is nonmonotone. -/
theorem active_launch_radius (P : ℝ → ℝ) {ℓ : ℝ} (size : 0 < ℓ)
    (cont : ContinuousOn P (Icc (0.70 * ℓ) (0.75 * ℓ)))
    (diff : ∀ x ∈ Ioo (0.70 * ℓ) (0.75 * ℓ), DifferentiableAt ℝ P x)
    (hot : P (0.70 * ℓ) = 480652.9902) (cold : P (0.75 * ℓ) = 0.0003204353268) :
    ∃ r ∈ Ioo (0.70 * ℓ) (0.75 * ℓ), 9613000 < -deriv P r * ℓ := by
  obtain ⟨r, hr, slope⟩ := exists_deriv_eq_slope P (by linarith : 0.70 * ℓ < 0.75 * ℓ)
    cont (fun x hx => (diff x hx).differentiableWithinAt)
  refine ⟨r, hr, ?_⟩
  rw [slope, hot, cold]
  field_simp
  nlinarith

/-- Measurements in the full toroidal chart of a possible smooth scalar
equilibrium for a radial pressure profile. The angular equations are needed
only at regular pressure levels. All field components and their periods are free. -/
structure RoundBandData (P : ℝ → ℝ) (ℓ R₀ μ : ℝ) where
  field : ℝ → ℂ → ℂ
  point : ℝ → ℝ → ℂ
  leaves : ∀ r ∈ Ioo (0.70 * ℓ) (0.75 * ℓ), deriv P r ≠ 0 →
    Differentiable ℝ (field r) ∧
    (∀ z, (fderiv ℝ (field r) z I).im = (fderiv ℝ (field r) z 1).re) ∧
    (∀ z, (fderiv ℝ (field r) z I).re = -(fderiv ℝ (field r) z 1).im) ∧
    Bornology.IsBounded (range (field r))
  radial : ∀ r ∈ Ioo (0.70 * ℓ) (0.75 * ℓ),
    DifferentiableAt ℝ (fun v => strength (field v 0)) r
  balance : ∀ r ∈ Ioo (0.70 * ℓ) (0.75 * ℓ), deriv P r ≠ 0 → ∀ k ∈ Icc (-1 : ℝ) 1,
    μ * deriv P r = normalForce (fun v => field v (point v k)) R₀ r k

/-- At every finite size the actual two prescribed thermal plateaus rule
out every field obeying the static equations in this complete curved band. -/
theorem no_dilute_launch (P : ℝ → ℝ) {ℓ R₀ μ : ℝ}
    (size : 0 < ℓ) (major : 0.75 * ℓ < R₀) (hm : 0 < μ) (smooth : ContDiff ℝ 1 P)
    (hot : P (0.70 * ℓ) = 480652.9902) (cold : P (0.75 * ℓ) = 0.0003204353268) :
    ¬ Nonempty (RoundBandData P ℓ R₀ μ) := by
  rintro ⟨d⟩
  obtain ⟨r, hr, lower⟩ := active_launch_radius P size smooth.continuous.continuousOn
    (fun _ _ => (smooth.differentiable (by norm_num)).differentiableAt) hot cold
  have active : deriv P r ≠ 0 := by
    intro h
    norm_num [h] at lower
  have regular := (smooth.continuous_deriv le_rfl).continuousAt.eventually_ne active
  apply no_regular_band d.field d.point (lt_trans (by positivity) hr.1)
    (hr.2.trans major) hm active _ (d.radial r hr) (d.balance r hr active)
  filter_upwards [Ioo_mem_nhds hr.1 hr.2, regular] with v hv hreg
  exact d.leaves v hv hreg

/-- One operating input with the prescribed exact radial launch excludes
the joint design at any declared pulse duration, even with a free magnetic
field. The readout binds the pressure to the same realized operating history. -/
theorem no_round_robust_design {D Θ W : Type*} (c : Bridge.DesignContracts D Θ W)
    (spec : D → Θ → Contract.PulseSpec)
    (kinetics : ∀ d θ, W → Contract.PulseKinetics (spec d θ).duration)
    (realizes : ∀ d θ, W → Contract.PulseHistory (spec d θ).duration → Prop)
    (d : D) (U : Set Θ) {θ : Θ} (admissible : θ ∈ U)
    (P : W → ℝ → ℝ) {ℓ R₀ μ : ℝ} (size : 0 < ℓ) (major : 0.75 * ℓ < R₀) (hm : 0 < μ)
    (equil : ∀ w, c.equilibrium d θ w → Nonempty (RoundBandData (P w) ℓ R₀ μ))
    (readout : ∀ w h, realizes d θ w h → Contract.FinitePulsePerformance (spec d θ) h →
      ContDiff ℝ 1 (P w) ∧ P w (0.70 * ℓ) = 480652.9902 ∧ P w (0.75 * ℓ) = 0.0003204353268) :
    ¬ Bridge.RobustDesign (c.withFinitePulse spec kinetics realizes) d U := by
  intro robust
  obtain ⟨w, h, eqn, _, real, _, met, _⟩ :=
    (Bridge.DesignContracts.robust_withFinitePulse_iff c spec kinetics realizes d U).mp
      robust θ admissible
  obtain ⟨sm, hot, cold⟩ := readout w h real met
  exact no_dilute_launch (P w) size major hm sm hot cold (equil w eqn)

/-- For an outward pressure drop, the nonnegative poloidal bending term
strengthens the obstruction. A two-sided force error e is in Pa/m here. -/
theorem falling_pressure_error {R₀ r q K slope e Ein Eout : ℝ} (major : r < R₀)
    (hr : 0 < r) (bend : 0 ≤ K)
    (inside : (R₀ - r) ^ 2 * Ein = q * (R₀ - r) ^ 2 + slope + K / (R₀ - r))
    (outside : (R₀ + r) ^ 2 * Eout = q * (R₀ + r) ^ 2 + slope + K / (R₀ + r))
    (ei : |Ein| ≤ e) (eo : |Eout| ≤ e) : 2 * R₀ * r * (-q) ≤ (R₀ ^ 2 + r ^ 2) * e := by
  have hcmp : K / (R₀ + r) ≤ K / (R₀ - r) :=
    div_le_div_of_nonneg_left bend (sub_pos.mpr major) (by linarith)
  nlinarith only [inside, outside, hcmp,
    mul_le_mul_of_nonneg_left (abs_le.mp ei).2 (sq_nonneg (R₀ - r)),
    mul_le_mul_of_nonneg_left (abs_le.mp eo).1 (sq_nonneg (R₀ + r))]

/-- The same arbitrary pressure profile can be held in a straight periodic
tube by a purely axial field. Its azimuthal current has zero axial flux. -/
theorem straight_pressure_balance (P : ℝ → ℝ) {C μ r dp : ℝ}
    (diff : HasDerivAt P dp r) (margin : 0 < C - 2 * μ * P r) :
    let axial := fun x => Real.sqrt (C - 2 * μ * P x)
    μ * dp = -(axial r) * deriv axial r := by
  dsimp only
  have grad := (((diff.const_mul (2 * μ)).const_sub C).sqrt margin.ne').deriv
  rw [grad]
  have hz := (Real.sqrt_pos.mpr margin).ne'
  generalize Real.sqrt (C - 2 * μ * P r) = z at hz ⊢
  field_simp

/-- A circle in the new cross-section coordinates is a slightly deformed
pressure contour in ordinary Euclidean cylindrical coordinates. -/
def warpedCoordinate (R₀ R : ℝ) : ℝ := (R ^ 2 - R₀ ^ 2) / (2 * R₀)

def warpedFlux (R₀ scale R Z : ℝ) : ℝ := scale / 2 * (warpedCoordinate R₀ R ^ 2 + Z ^ 2)

private theorem coordinate_deriv (R₀ R : ℝ) (major : 0 < R₀) :
    HasDerivAt (warpedCoordinate R₀) (R / R₀) R := by
  unfold warpedCoordinate
  apply ((((hasDerivAt_id' R).pow 2).sub_const (R₀ ^ 2)).div_const (2 * R₀)).congr_deriv
  norm_num
  field_simp [major.ne']

private theorem flux_deriv (R₀ scale R Z : ℝ) (major : 0 < R₀) :
    HasDerivAt (fun v => warpedFlux R₀ scale v Z) (scale * warpedCoordinate R₀ R * R / R₀) R := by
  unfold warpedFlux
  convert (((coordinate_deriv R₀ R major).pow 2).add_const (Z ^ 2)).const_mul (scale / 2) using 1
  ring

/-- The actual polynomial flux satisfies the Grad–Shafranov PDE with
I dI/dψ = −scale and μ dp/dψ = −scale/R₀². -/
theorem warped_flux_balance {R₀ R Z scale : ℝ} (major : 0 < R₀) (cyl : 0 < R) :
    deriv (fun x => deriv (fun v => warpedFlux R₀ scale v Z) x) R -
      deriv (fun v => warpedFlux R₀ scale v Z) R / R +
      deriv (fun x => deriv (warpedFlux R₀ scale R) x) Z -
      scale - scale * R ^ 2 / R₀ ^ 2 = 0 := by
  have dZ (x : ℝ) : HasDerivAt (warpedFlux R₀ scale R) (scale * x) x := by
    unfold warpedFlux
    apply ((((hasDerivAt_id' x).pow 2).const_add (warpedCoordinate R₀ R ^ 2)).const_mul
      (scale / 2)).congr_deriv
    norm_num
    ring
  simp_rw [(flux_deriv R₀ scale _ Z major).deriv, (dZ _).deriv]
  have dR := (((coordinate_deriv R₀ R major).const_mul scale).mul (hasDerivAt_id R)).div_const R₀
  have radial := dR.deriv
  change deriv (fun v => scale * warpedCoordinate R₀ v * v / R₀) R = _ at radial
  have height := ((hasDerivAt_id Z).const_mul scale).deriv
  change deriv (fun v => scale * v) Z = _ at height
  rw [radial, height]
  dsimp
  field_simp [major.ne', cyl.ne']
  ring

/-- Exact distance between the warped coordinate and a Euclidean offset:
its size on a fixed tube is quadratic in minor distance and inverse in
major radius. -/
theorem warp_displacement {R₀ x : ℝ} (major : 0 < R₀) :
    warpedCoordinate R₀ (R₀ + x) - x = x ^ 2 / (2 * R₀) := by
  unfold warpedCoordinate
  field_simp [major.ne']
  ring

end PlasmaLean.Design.ConcentricPressureBand
