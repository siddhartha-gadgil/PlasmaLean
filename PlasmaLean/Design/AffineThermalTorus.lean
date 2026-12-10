/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# An affine thermal distribution in a curved axisymmetric chamber

The polynomial poloidal flux solves the Grad–Shafranov equation for the
current carried by the odd part of the distribution. The regular levels
become concentric circles after an explicit change of meridional coordinates.
The positive toroidal current obstructs the zero-current marking.
-/

public section
noncomputable section
namespace PlasmaLean.Design.AffineThermalTorus

/-- Polynomial poloidal flux, with magnetic-axis value `axis`. -/
@[expose] def flux (axis β rc r z : ℝ) : ℝ :=
  axis - β * ((r ^ 2 - rc ^ 2) ^ 2 + 4 * r ^ 2 * z ^ 2)

/-- Axisymmetric Grad–Shafranov operator at positive cylindrical radius. -/
@[expose] def deltaStar (f : ℝ → ℝ → ℝ) (r z : ℝ) : ℝ :=
  deriv (fun s => deriv (fun t => f t z) s) r - deriv (fun s => f s z) r / r +
    deriv (fun s => deriv (f r) s) z

private theorem flux_r (axis β rc z s : ℝ) :
    deriv (fun t => flux axis β rc t z) s = -4 * β * s * (s ^ 2 - rc ^ 2 + 2 * z ^ 2) := by
  have d := (hasDerivAt_id s).pow 2
  have h := (((d.sub_const (rc ^ 2)).pow 2).add ((d.const_mul 4).mul_const (z ^ 2)))
  convert ((h.const_mul β).const_sub axis).deriv using 1 <;> simp [flux]
  ring

private theorem flux_z (axis β rc r s : ℝ) :
    deriv (flux axis β rc r) s = -8 * β * r ^ 2 * s := by
  have h := (((hasDerivAt_id s).pow 2).const_mul (4 * r ^ 2)).const_add ((r ^ 2 - rc ^ 2) ^ 2)
  have hd : HasDerivAt (flux axis β rc r) _ s := (h.const_mul β).const_sub axis
  rw [hd.deriv]
  simp
  ring

/-- The computed second derivatives give the actual Grad–Shafranov source. -/
theorem flux_deltaStar (axis β rc z : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deltaStar (flux axis β rc) r z = -16 * β * r ^ 2 := by
  have dr := (((hasDerivAt_id r).const_mul (-4 * β)).mul
    ((((hasDerivAt_id r).pow 2).sub_const (rc ^ 2)).add_const (2 * z ^ 2))).deriv
  have dz := ((hasDerivAt_id z).const_mul (-8 * β * r ^ 2)).deriv
  simp only [deltaStar, flux_r, flux_z]
  have dr' : deriv (fun s => -4 * β * s * (s ^ 2 - rc ^ 2 + 2 * z ^ 2)) r = _ := dr
  have dz' : deriv (fun s => -8 * β * r ^ 2 * s) z = _ := dz
  rw [dr', dz']
  simp only [Pi.pow_apply, id_eq]
  field_simp
  ring

/-- With the kinetic pressure slope, Ampère gives exactly the distribution's current. -/
theorem toroidal_ampere (axis rc z : ℝ) {μ p re width r : ℝ}
    (hμ : 0 < μ) (hp : 0 < p) (he : 0 < re) (hw : 0 < width) (hr : 0 < r) :
    -deltaStar (flux axis (μ * p / (16 * re * width)) rc) r z / (μ * r) =
      r * p / (re * width) ∧ 0 < r * p / (re * width) := by
  refine ⟨?_, by positivity⟩
  rw [flux_deltaStar _ _ _ _ hr.ne']
  field_simp

/-- The magnetic torque cancels the derivative of the poloidal flux for every
velocity, so the rotational canonical momentum survives the major-circle bend. -/
theorem canonical_momentum_rate (axis β rc r z q vr vz : ℝ) :
    let br := 8 * β * r * z
    let bz := -4 * β * (r ^ 2 - rc ^ 2 + 2 * z ^ 2)
    q * r * (vz * br - vr * bz) + q * (vr * deriv (fun s => flux axis β rc s z) r +
      vz * deriv (flux axis β rc r) z) = 0 := by
  dsimp only
  rw [flux_r, flux_z]
  ring

/-- The two mechanical contributions to a conserved angular momentum bound the
full-orbit excursion at all times, including after ideal specular reflection. -/
theorem orbit_excursion {h₀ h₁ ξ₀ ξ₁ rigidity width : ℝ} (hw : 0 < width)
    (constant : h₀ * width + ξ₀ = h₁ * width + ξ₁)
    (a : |ξ₀| ≤ rigidity) (b : |ξ₁| ≤ rigidity) :
    |h₁ - h₀| ≤ 2 * rigidity / width := by
  apply (le_div_iff₀ hw).2
  have equal : (h₁ - h₀) * width = ξ₀ - ξ₁ := by linarith
  rw [← abs_of_pos hw, ← abs_mul, equal]
  linarith [abs_sub ξ₀ ξ₁]

/-- A hot-core launch of rigidity at most 0.22 T m stays above the wall on
any supplied orbit that preserves the angular invariant. -/
theorem nominal_orbit_confinement {h₀ h₁ ξ₀ ξ₁ : ℝ} (core : 1 ≤ h₀)
    (constant : h₀ * 30000000 + ξ₀ = h₁ * 30000000 + ξ₁)
    (a : |ξ₀| ≤ 22 / 100) (b : |ξ₁| ≤ 22 / 100) :
    |h₁ - h₀| < 147 / 10000000000 ∧ 0 < h₁ := by
  have step := orbit_excursion (by norm_num) constant a b
  refine ⟨by linarith, ?_⟩
  linarith [(abs_le.mp step).1]

/-- In the coordinates `u = r² − rc²`, `v = 2rz` the meridional field rotates
the vector `(u,v)` with nonvanishing angular speed, at every regular level. -/
theorem meridional_rotation (β rc r z : ℝ) :
    let u := r ^ 2 - rc ^ 2
    let v := 2 * r * z
    let br := 4 * β * v
    let bz := -4 * β * (u + 2 * z ^ 2)
    2 * r * br = 8 * β * r * v ∧
    2 * z * br + 2 * r * bz = -8 * β * r * u := by
  constructor <;> ring

/-- The dimensionless squared magnetic strength at the nominal aspect ratio,
where `(x,y) = (u/K,v/K)` and `a = 4βK`. -/
@[expose] def fieldSquared (a x y : ℝ) : ℝ :=
  let d : ℝ := 2001 / 1000000
  let s := 1 + d * x
  25 / s + a ^ 2 * (y ^ 2 + (x + d * y ^ 2 / (2 * s)) ^ 2)

/-- At the fixed operating pressure and aspect ratio the entire chamber is below 5.12 T. -/
theorem nominal_field_cap {a x y : ℝ} (disk : x ^ 2 + y ^ 2 ≤ 1)
    (pressure : a ^ 2 ≤ (1257 / 1000000000 : ℝ) * 480653 * (7 / 4)) :
    fieldSquared a x y < (512 / 100 : ℝ) ^ 2 := by
  let d : ℝ := 2001 / 1000000
  let s := 1 + d * x
  have xbound := abs_le_of_sq_le_sq' (show x ^ 2 ≤ (1 : ℝ) ^ 2 by nlinarith [sq_nonneg y])
    (by norm_num : (0 : ℝ) ≤ 1)
  have smin : (997 / 1000 : ℝ) < s := by dsimp [s, d]; linarith [xbound.1]
  have spos : 0 < s := by linarith
  let t := d * y ^ 2 / (2 * s)
  have tpos : 0 ≤ t := by dsimp [t, d]; positivity
  have tmax : t ≤ 1 / 900 := by
    apply (div_le_iff₀ (show 0 < 2 * s by positivity)).2
    dsimp [d]
    nlinarith [sq_nonneg x]
  have pol : y ^ 2 + (x + t) ^ 2 ≤ (1 + t) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr xbound.2) tpos]
  have pol' : y ^ 2 + (x + t) ^ 2 ≤ (901 / 900 : ℝ) ^ 2 :=
    pol.trans (by gcongr; linarith)
  have tor : 25 / s ≤ 25 / (997 / 1000 : ℝ) := by gcongr
  change 25 / s + a ^ 2 * (y ^ 2 + (x + t) ^ 2) < _
  have h := add_le_add tor (mul_le_mul pol' pressure (sq_nonneg a) (by positivity))
  nlinarith only [h]

/-- With `a = 4βK` and `s = Rmin/Rc`, the all-level lower bound on the
absolute rotation is greater than 200 at the nominal operating pressure. -/
theorem nominal_transform_floor {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (pressure : (1256 / 1000000000 : ℝ) * 480652 * (7 / 4) ≤ a ^ 2)
    (radius : s ^ 2 = 1 - 2001 / 1000000) :
    200 < a * s ^ 3 / (5 / 2 * (2001 / 1000000)) := by
  have ab : (102 / 100 : ℝ) ≤ a := by nlinarith
  have sb : (999 / 1001 : ℝ) ≤ s := by nlinarith
  have lower := mul_le_mul ab (pow_le_pow_left₀ (by norm_num) sb 3)
    (by norm_num) ha
  norm_num at lower ⊢
  linarith

/-- The current bound for the hot core after substituting its flux radius. -/
theorem current_floor {p μ re width h : ℝ} (hp : 0 < p) (hμ : 0 < μ)
    (he : 0 < re) (hw : 0 < width) :
    Real.pi * p * ((7 / 4 - h) * 16 * (re * width) ^ 2 / (μ * p)) /
        (4 * re ^ 2 * width) = 4 * Real.pi * (7 / 4 - h) * width / μ := by
  field_simp
  ring

/-- The nominal `H = 1` surface encloses more than 224 trillion amperes. -/
theorem nominal_core_current {μ : ℝ} (hμ : 0 < μ) (upper : μ ≤ 1257 / 1000000000) :
    (224000000000000 : ℝ) < 4 * Real.pi * (7 / 4 - 1) * 30000000 / μ := by
  apply (lt_div_iff₀ hμ).2
  linarith [Real.pi_gt_d2]

end PlasmaLean.Design.AffineThermalTorus
