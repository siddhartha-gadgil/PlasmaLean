/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ReflectedThermalPedestal
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Finite radial curvature of a relativistic thermal pedestal

The analytic continuation in N-334 uses the exact axial and angular momenta.
The results here concern the charge forcing, the regular-axis Volterra
equations, matching of end data and loss of winding deep in the core.
-/

public section
noncomputable section
namespace PlasmaLean.Design.CylindricalThermalPedestal

open MeasureTheory Filter Set Real
open scoped Topology

/-- A translated cutoff derivative gives precisely the canonical shift in its
first moment. The centered derivative has integral minus one. -/
theorem translated_moment {k : ℝ → ℝ} (hk : Integrable k)
    (h₁ : Integrable (fun x => x * k x)) (mass : ∫ x, k x = -1)
    (center : ∫ x, x * k x = 0) (s : ℝ) :
    (∫ x, x * k (x + s)) = s := by
  calc
    _ = ∫ x : ℝ, (fun y => (y - s) * k y) (x + s) := by simp
    _ = ∫ x : ℝ, (x - s) * k x :=
      integral_add_right_eq_self (μ := volume) (fun y : ℝ => (y - s) * k y) s
    _ = (∫ x, x * k x) - s * ∫ x, k x := by
      simp_rw [sub_mul]
      rw [integral_sub h₁ (hk.const_mul s), integral_const_mul]
    _ = s := by rw [mass, center]; ring

/-- Once Fubini has exposed the signed shift, the first moment of the width
response is its charge-weighted covariance with the sum of the momenta. -/
theorem charge_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s z : X → ℝ) (k : ℝ → ℝ) (hk : Integrable k)
    (h₁ : Integrable (fun x => x * k x)) (mass : ∫ x, k x = -1)
    (center : ∫ x, x * k x = 0) :
    (∫ w, z w * (∫ x, x * k (x + s w)) ∂μ) = ∫ w, z w * s w ∂μ := by
  simp_rw [translated_moment hk h₁ mass center]

/-- For singly charged D, T and electrons, common temperature and neutrality
leave the mean rest-plus-kinetic energies to determine the covariance sign.
The scaled variances follow by momentum integration by parts. -/
theorem variance_sign {θ d t e VD VT VE : ℝ} (temp : 0 < θ)
    (hD : e < d) (hT : e < t)
    (dvar : VD = θ * (d + θ)) (tvar : VT = θ * (t + θ)) (evar : VE = θ * (e + θ)) :
    0 < VD + VT - 2 * VE := by
  nlinarith only [dvar, tvar, evar, mul_pos temp (sub_pos.mpr hD),
    mul_pos temp (sub_pos.mpr hT)]

/-- At a fixed radius the screened Poisson first variation cannot vanish
identically when a canonical-width source survives. -/
theorem first_potential_forced {φ χ f : ℝ → ℝ} {x ε₀ : ℝ}
    (screened : -ε₀ * deriv (deriv φ) x + χ x * φ x = f x)
    (charged : f x ≠ 0) : φ ≠ 0 := by
  intro hz
  apply charged
  simpa [hz] using screened.symm

/-- The force-free reference must include the quadratic part even when the
axis moves to minus infinity in layer coordinates. -/
theorem core_ray {R x : ℝ} (hR : 0 < R) (inner : -R ≤ x) (hot : x ≤ 0) :
    x + x ^ 2 / (2 * R) ≤ x / 2 := by
  have h := mul_nonpos_of_nonpos_of_nonneg hot (by linarith : 0 ≤ x + R)
  field_simp [hR.ne']
  nlinarith only [h]

/-- The radial Volterra kernel of the poloidal field has no inverse-radius
singularity after imposing regularity at the axis. -/
theorem radial_kernel {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ a / b ∧ a / b ≤ 1 := by
  have hb := lt_of_lt_of_le ha hab
  exact ⟨(div_pos ha hb).le, (div_le_one hb).mpr hab⟩

/-- A screened electric comparison and a magnetic initial-value estimate
close as soon as their product, proportional to inverse radius, is small. -/
theorem unique_coupling {d k : ℝ} (hd : 0 ≤ d) (hk : k < 1)
    (response : d ≤ k * d) : d = 0 := by
  by_contra! hn
  have h := mul_lt_mul_of_pos_right hk (lt_of_le_of_ne hd (Ne.symm hn))
  linarith

/-- The two magnetic components and central total pressure can be adjusted
independently in the planar asymptotic shooting map. Inputs are the
tangential magnetic change and target pressure change. -/
theorem endpoint_linear_solve {a u μ densityT d₁ d₂ p s c : ℝ}
    (ha : 0 < a) (hu : 0 < u) (hμ : 0 < μ) (hc : 0 < densityT) :
    ∃ pressure angle cold : ℝ,
      μ / a * pressure + s * angle = d₁ ∧
      (a + u) * angle = d₂ ∧ c * pressure + densityT * cold = p := by
  let angle := d₂ / (a + u)
  let pressure := (d₁ - s * angle) * a / μ
  refine ⟨pressure, angle, (p - c * pressure) / densityT, ?_, ?_, ?_⟩
  · dsimp only [pressure]
    field_simp
    ring
  · dsimp only [angle]
    field_simp [show a + u ≠ 0 by positivity]
  · field_simp
    ring

/-- A pointwise bound on an ordinary axial current on the entire disk
controls its signed meridional Ampère integral by the actual disk area. -/
theorem enclosed_moment {j : ℝ → ℝ} {r cap : ℝ} (hr : 0 ≤ r)
    (cont : Continuous j) (small : ∀ x ∈ Icc 0 r, |j x| ≤ cap) :
    |∫ x in (0 : ℝ)..r, x * j x| ≤ cap * (r ^ 2 / 2) := by
  have finite := (continuous_id.mul cont).intervalIntegrable (μ := volume) 0 r
  have comp (c : ℝ) := (continuous_const.mul continuous_id :
    Continuous (fun x : ℝ => c * x)).intervalIntegrable (μ := volume) 0 r
  have pos := intervalIntegral.integral_mono_on hr finite (comp cap) (by
    intro x hx
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (abs_le.mp (small x hx)).2 hx.1)
  have neg := intervalIntegral.integral_mono_on hr (comp (-cap)) finite (by
    intro x hx
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (abs_le.mp (small x hx)).1 hx.1)
  change (∫ x in (0 : ℝ)..r, x * j x) ≤ ∫ x in (0 : ℝ)..r, cap * x at pos
  change (∫ x in (0 : ℝ)..r, -cap * x) ≤ ∫ x in (0 : ℝ)..r, x * j x at neg
  rw [intervalIntegral.integral_const_mul, integral_id] at pos neg
  apply abs_le.mpr
  constructor <;> linarith

/-- If the radial integral in Ampère's law is exponentially small on a core
disk, its field-line rotation over a complete axial period shares the bound. -/
theorem core_rotation {Bθ Bz r L ω current cap : ℝ} (hr : 0 < r)
    (hz : 4 ≤ Bz) (hL : 0 ≤ L) (ampere : r * Bθ = current)
    (bound : |current| ≤ cap * r ^ 2)
    (rotation : ω = L * Bθ / (2 * π * r * Bz)) :
    |ω| ≤ L * cap / (8 * π) := by
  have hπ : 0 < π := pi_pos
  have hBz : 0 < Bz := by linarith
  have hcap : 0 ≤ cap := (nonneg_of_mul_nonneg_left
    (abs_nonneg current |>.trans bound) (sq_pos_of_pos hr))
  rw [← ampere, abs_mul, abs_of_pos hr] at bound
  have hb : |Bθ| ≤ cap * r := by
    apply le_of_mul_le_mul_left (a := r) _ hr
    nlinarith only [bound]
  rw [rotation, abs_div, abs_mul, abs_of_nonneg hL, abs_of_pos (by positivity : 0 < 2 * π * r * Bz)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hb (mul_nonneg hL (show 0 ≤ 8 * π by positivity))
  have h₂ := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ 2 * π * r * L * cap by positivity)
  nlinarith only [h₁, h₂]

/-- A period bounded by any fixed power of the layer radius cannot rescue
the core winding when the causal charge-current moment has an exponential tail. -/
theorem polynomial_period_excludes {C γ power target : ℝ} (hγ : 0 < γ) (ht : 0 < target)
    {ι : ℝ → ℝ} (bound : ∀ᶠ R in atTop, |ι R| ≤ C * (R ^ power * exp (-γ * R))) :
    ∀ᶠ R in atTop, |ι R| < target := by
  have lim : Tendsto (fun R : ℝ => C * (R ^ power * exp (-γ * R))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero power γ hγ)
  filter_upwards [bound, lim.eventually_lt_const ht] with R hR hsmall
  exact hR.trans_lt hsmall

/-- Signed current required for a specified rotation on any regular circular
flux surface, independent of the kinetic ansatz. -/
theorem winding_current {r Bz Bθ μ L I ι : ℝ}
    (ampere : μ * I = 2 * π * r * Bθ)
    (turn : 2 * π * r * Bz * ι = L * Bθ) :
    μ * L * I = 4 * π ^ 2 * r ^ 2 * Bz * ι := by
  linear_combination L * ampere - (2 * π * r) * turn

end PlasmaLean.Design.CylindricalThermalPedestal
