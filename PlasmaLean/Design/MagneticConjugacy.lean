/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Analytic.Uniqueness
public import PlasmaLean.Design.LandremanEquilibrium
import Mathlib.Tactic

/-! # Euclidean force under a magnetic flux conjugacy

The first tests concern samples on one surface of the covector pulled back
with the **physical** Euclidean metric. The Fourier obstruction applies to
radial deformations of the actual N-220 toroidal coordinate lines.
-/

public section
noncomputable section
namespace PlasmaLean.Design.MagneticConjugacy
open Matrix Set Filter MeasureTheory
open scoped Topology

/-- Column indices represent the three functions evaluated by the same
three linear functionals (point samples or Fourier coefficients). -/
def columns (x y z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x 0, y 0, z 0; x 1, y 1, z 1; x 2, y 2, z 2]

theorem span_forces_zero (x y : Fin 3 → ℝ) (u v : ℝ) :
    (columns x y (fun i => u * x i + v * y i)).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [columns, Matrix.of_apply]
  ring

/-- A multiplier of magnetic flux and a pressure profile exist exactly
when the normalized leaf force is affine in the metric magnetic strength. -/
theorem leaf_force_iff {X : Type*} (force strength : X → ℝ) {a da μ dp : ℝ}
    (nonzero : a ≠ 0) :
    (∀ x, a ^ 2 * force x - a * da * strength x = μ * dp) ↔
    ∀ x, force x = μ * dp / a ^ 2 + da / a * strength x := by
  constructor <;> intro h x <;> specialize h x
  · field_simp [nonzero]
    nlinarith [h]
  · field_simp [nonzero] at h
    nlinarith [h]

/-- Given primitives of the two leaf functions, the field amplitude is
exponential in the primitive of its logarithmic derivative. -/
theorem recovered_amplitude {v : ℝ → ℝ} {r V a₀ : ℝ} (h : HasDerivAt v V r) :
    HasDerivAt (fun s => a₀ * Real.exp (v s)) (a₀ * Real.exp (v r) * V) r := by
  simpa [mul_assoc] using h.exp.const_mul a₀

/-- The radial deformation has linearly independent mean, in-phase, and
quadrature coefficients whenever it actually changes cross-sectional area. -/
def radialLimit (A m : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; -A, A, 0; 0, 0, m * A]

theorem radial_symbol (A m : ℝ) : (radialLimit A m).det = 2 * m * A ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [radialLimit, Matrix.of_apply]
  ring

/-- A nonzero leading determinant rejects the exact ansatz for all
sufficiently weak finite shapes, even for unbounded attempted profile slopes. -/
theorem eventually_full_rank {ι : Type*} {l : Filter ι} {A m : ℝ}
    (changesArea : A ≠ 0) (poloidal : m ≠ 0)
    {M : ι → Matrix (Fin 3) (Fin 3) ℝ} (limit : Tendsto M l (𝓝 (radialLimit A m))) :
    ∀ᶠ i in l, (M i).det ≠ 0 := by
  have ct : Continuous (fun X : Matrix (Fin 3) (Fin 3) ℝ => X.det) :=
    continuous_id.matrix_det
  have h := ct.continuousAt.tendsto.comp limit
  apply h.eventually_ne
  rw [radial_symbol]
  exact mul_ne_zero (mul_ne_zero (by norm_num) poloidal) (pow_ne_zero 2 changesArea)

/-- The multiplier of a smooth one-form cannot remove a nonzero Frobenius
density. In vector coordinates the extra term is the scalar triple product
of a vector with itself and the gradient of the multiplier. -/
theorem multiplying_twist (a x y z dx dy dz cx cy cz : ℝ) :
    (a * x) * (a * cx + dy * z - dz * y) + (a * y) * (a * cy + dz * x - dx * z) +
      (a * z) * (a * cz + dx * y - dy * x) = a ^ 2 * (x * cx + y * cy + z * cz) := by ring

/-- Only the twist of the direction needs to be analytic. The physical field
may have an arbitrary nonanalytic amplitude which stays nonzero near the core point. -/
theorem zero_parallel_current {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {x : E} {twist current amplitude : E → ℝ}
    (analytic : AnalyticOnNhd ℝ twist Ω) (connected : IsPreconnected Ω) (inside : x ∈ Ω)
    (split : ∀ y, current y = amplitude y ^ 2 * twist y)
    (nonvanishing : ∀ᶠ y in 𝓝 x, amplitude y ≠ 0) (vacuum : current =ᶠ[𝓝 x] 0) :
    EqOn current 0 Ω := by
  have localZero : twist =ᶠ[𝓝 x] 0 := by
    filter_upwards [vacuum, nonvanishing] with y hy hn
    have h : amplitude y ^ 2 * twist y = 0 := by simpa [split] using hy
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hn)
  have global := analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero connected inside localZero
  intro y hy
  rw [split, global hy]
  simp

/-- `A,C,G` are the diagonal entries of a positive definite pullback metric;
`D,E,F` are its xy, xz and yz entries. The signed jet is evaluated at the
two points related by the Euclidean half-turn around the z-axis. -/
def sectionTwist (σ b s t d e A C G D E F : ℝ) : ℝ :=
  σ * b * (D * (E * d - D * σ * s) + C * (A * σ * s - F * e + G * σ * t) +
    F * (C * e - F * σ * t - A * d))

theorem paired_twist (b s t d e A C G D E F : ℝ) :
    (sectionTwist 1 b s t d e A C G D E F +
      sectionTwist (-1) b s t d e A C G D E F) / 2 =
    b * (s * (A * C - D ^ 2) + t * (C * G - F ^ 2)) := by unfold sectionTwist; ring

theorem no_affine_vacuum {b s t d e A C G D E F : ℝ} (bpos : 0 < b)
    (spos : 0 < s) (tpos : 0 < t) (xy : 0 < A * C - D ^ 2) (yz : 0 < C * G - F ^ 2) :
    ¬(sectionTwist 1 b s t d e A C G D E F = 0 ∧
      sectionTwist (-1) b s t d e A C G D E F = 0) := by
  rintro ⟨hp, hn⟩
  have h := paired_twist b s t d e A C G D E F
  rw [hp, hn] at h
  linarith only [h, mul_pos bpos (add_pos (mul_pos spos xy) (mul_pos tpos yz))]

open PlasmaLean.Fields LandremanEquilibrium in
/-- Actual derivative of Landreman family 1 at the two symmetry-section points.
The sign of x₀ changes exactly the two entries contributing to the positive mean twist. -/
theorem first_seed_jet {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {x : Space}
    (hy : x 1 = 0) (hz : x 2 = 0) (hx : (x 0) ^ 2 = a ^ 2) (v : Space) :
    (fderiv ℝ (field a b) x v) 0 = 2 * x 0 * v 2 - a / b * v 1 ∧
    (fderiv ℝ (field a b) x v) 1 = -(b / a) * v 0 ∧
    (fderiv ℝ (field a b) x v) 2 = -(2 * x 0 / a ^ 2) * v 0 := by
  have s : sF a b x = 1 := by simp [sF, hx, hy, ha]
  have R : rad a b x = 1 := by simp [rad, s, hz]
  have f : Fr a b x = 1 := by simp [Fr, R]
  have domain : x ∈ U a b := by change 0 < rad a b x; simp [R]
  rw [(field_hasFDerivAt a b x domain).fderiv]
  obtain ⟨d₀, d₁, d₂⟩ := fieldDeriv_apply a b x v
  rw [d₀, d₁, d₂]
  simp [dQuot, dN0, dN1, N0, N1, dsF, dFr, drad, s, f, hy, hz, pr]
  field_simp [ha, hb]
  ring_nf
  simp [hx]
  ring

/-- The helical shear of the universal cover gives a compact current layer.
The exact primitive exposes the sign of the pressure change across its support. -/
theorem shear_primitive {κ : ℝ → ℝ} {r k' : ℝ} (h : HasDerivAt κ k' r) :
    HasDerivAt (fun s => s ^ 2 * κ s ^ 2 / 2)
      (r * κ r * (2 * κ r + r * k') - r * κ r ^ 2) r := by
  convert (((hasDerivAt_id r).pow 2).mul (h.pow 2)).div_const 2 using 1 <;> simp
  ring

theorem shear_drop {a b : ℝ} {κ k' : ℝ → ℝ} (ha : κ a = 0) (hb : κ b = 0)
    (dk : ∀ t ∈ uIcc a b, HasDerivAt κ (k' t) t)
    (force : IntervalIntegrable (fun t => t * κ t * (2 * κ t + t * k' t)) volume a b)
    (work : IntervalIntegrable (fun t => t * κ t ^ 2) volume a b) :
    (∫ t in a..b, t * κ t * (2 * κ t + t * k' t)) = ∫ t in a..b, t * κ t ^ 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => shear_primitive (dk t ht)) (force.sub work)
  rw [intervalIntegral.integral_sub force work] at h
  simp [ha, hb] at h
  linarith

theorem pressure_drop_cap {drop : ℝ}
    (budget : 1.256e-6 * drop ≤ (5.2 ^ 2 - 5 ^ 2) * Real.log (1 / 0.95)) :
    drop < 84000 := by
  have exp := Real.quadratic_le_exp_of_nonneg (by norm_num : 0 ≤ (0.0515 : ℝ))
  have h : Real.log (1 / 0.95) < 0.0515 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith)
  linarith

end PlasmaLean.Design.MagneticConjugacy
