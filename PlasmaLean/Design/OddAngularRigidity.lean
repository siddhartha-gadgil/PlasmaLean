/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.ConformalWallCurrent
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

/-!
# Odd angular distributions on a sheared magnetic guide

N-341 projects the full stationary kinetic equation on each momentum
latitude. The arguments below verify the angular elimination, the analytic
extension, the vacuum critical-point test and the return-map obstruction.
-/

public section
noncomputable section
namespace PlasmaLean.Design.OddAngularRigidity
open Set Filter Matrix
open scoped Topology Matrix

/-- Restricting a quadratic polynomial, with arbitrary lower harmonics, to
the unit circle eliminates the trace-free part of its quadratic term. -/
theorem latitude_quadrupole {c l m A B C : ℝ}
    (eqn : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      c + l * x + m * y + A * x ^ 2 + 2 * B * x * y + C * y ^ 2 = 0) :
    A = C ∧ B = 0 := by
  have xp := eqn 1 0 (by norm_num)
  have xm := eqn (-1) 0 (by norm_num)
  have yp := eqn 0 1 (by norm_num)
  have ym := eqn 0 (-1) (by norm_num)
  have cross := eqn (3 / 5) (4 / 5) (by norm_num)
  constructor <;> linarith

/-- At fixed position and energy, two real components of transverse shear
are available. If either survives, all pitch derivatives agree. -/
theorem pitch_derivative {r A B S T : ℝ} {v : ℝ → ℝ} {s t : ℝ}
    (shear : S ≠ 0 ∨ T ≠ 0)
    (atS : r * A + v s * S = 0 ∧ r * B + v s * T = 0)
    (atT : r * A + v t * S = 0 ∧ r * B + v t * T = 0) : v s = v t := by
  rcases shear with h | h
  · have prod : (v s - v t) * S = 0 := by linarith [atS.1, atT.1]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right h)
  · have prod : (v s - v t) * T = 0 := by linarith [atS.2, atT.2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right h)

/-- The constant derivative on the open pitch interval gives a pure
parallel dipole. Oddness fixes the integration constant at its equator. -/
theorem latitude_linear {G : ℝ → ℝ} {k : ℝ}
    (odd : G 0 = -G 0) (slope : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt G k s) :
    EqOn G (fun s => k * s) (Ioo (-1 : ℝ) 1) := by
  have lin (s : ℝ) : HasDerivAt (fun t => k * t) k s := by
    simpa using (hasDerivAt_id' s).const_mul k
  apply isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun s hs => (slope s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (lin s).differentiableAt.differentiableWithinAt)
    (fun s hs => (slope s hs).deriv.trans (lin s).deriv.symm) (x := 0) (by norm_num)
  simp only [mul_zero]
  linarith

/-- An analytic shear diagnostic nonzero anywhere on a connected domain
cannot leave a continuous nonzero angular residual supported in its zero
set. This argument also crosses isolated nulls of the magnetic field. -/
theorem dense_shear_removes_residual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Set X} {T F : X → ℝ} (domain : IsOpen Ω) (connected : IsPreconnected Ω)
    (analytic : AnalyticOnNhd ℝ T Ω) (sheared : ∃ z ∈ Ω, T z ≠ 0)
    (regular : ContinuousOn F Ω) (rigidity : ∀ x ∈ Ω, T x ≠ 0 → F x = 0) :
    EqOn F (fun _ => 0) Ω := by
  intro x hx
  change F x = 0
  by_contra h
  have openPatch : ∀ᶠ y in 𝓝 x, F y ≠ 0 :=
    (regular x hx).continuousAt (domain.mem_nhds hx) |>.eventually_ne h
  have zero : ∀ᶠ y in 𝓝 x, T y = 0 := by
    filter_upwards [openPatch, domain.mem_nhds hx] with y hy hΩ
    by_contra hn
    exact hy (rigidity y hΩ hn)
  obtain ⟨z, hz, nonzero⟩ := sheared
  exact nonzero (analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero connected hx zero hz)

/-- In a vacuum basis aligned with the field at a critical point of
strength, the surviving Jacobian is a trace-free symmetric transverse
matrix. This gives its shear norm from the Bochner Laplacian. -/
theorem vacuum_shear_norm {a b c h lap : ℝ} (strength : h ≠ 0) (div : a + c = 0)
    (bochner : lap = 2 * (a ^ 2 + 2 * b ^ 2 + c ^ 2)) :
    ((a - c) / (2 * h)) ^ 2 + ((c - a) / (2 * h)) ^ 2 + 2 * (b / h) ^ 2 =
      lap / (2 * h ^ 2) := by
  rw [bochner, show c = -a by linarith]
  field_simp
  ring

/-- Zero screen shear and a positive vacuum strength Laplacian contradict
one another under the critical-point and divergence constraints. -/
theorem morse_requires_shear {a b c lap : ℝ} (div : a + c = 0)
    (bochner : lap = 2 * (a ^ 2 + 2 * b ^ 2 + c ^ 2)) (minimum : 0 < lap) :
    a ≠ c ∨ b ≠ 0 := by
  by_contra! vanish
  have h : a = 0 := by linarith [vanish.1]
  simp [h, ← vanish.1, vanish.2] at bochner
  linarith

/-- Solenoidality cancels conformal expansion of the cross section in
the magnetic-strength-weighted transverse metric. -/
theorem weighted_metric {s speedSlope divergence metric metricSlope : ℝ}
    (flux : speedSlope + s * divergence = 0)
    (shearFree : metricSlope = divergence * metric) :
    speedSlope * metric + s * metricSlope = 0 := by
  rw [shearFree]
  linear_combination metric * flux

/-- Linearized area-preserving returns in a rigid-rotation angle basis. -/
def shearMatrix (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, a; 0, 1]

theorem shear_comp (a b : ℝ) : shearMatrix a * shearMatrix b = shearMatrix (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The upper-right entry of the linearized return grows by the sum of the
actual twist increments along the orbit, including nonconstant increments. -/
theorem return_shear (a : ℕ → ℝ) (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (start : P 0 = shearMatrix 0)
    (iterate : ∀ n, P (n + 1) = shearMatrix (a n) * P n) (n : ℕ) :
    P n = shearMatrix (∑ j ∈ Finset.range n, a j) := by
  induction n with
  | zero => simpa using start
  | succ n ih => rw [iterate, ih, shear_comp, Finset.sum_range_succ, add_comm]

/-- Isometric holonomy on a compact graph bounds its Euclidean derivatives.
A strict positive twist precludes any such bound. -/
theorem twist_exceeds_bound {lo : ℝ} (positive : 0 < lo) (a : ℕ → ℝ)
    (twist : ∀ j, lo ≤ a j) (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (start : P 0 = shearMatrix 0)
    (iterate : ∀ n, P (n + 1) = shearMatrix (a n) * P n) (bound : ℝ) :
    ∃ n, bound < P n 0 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (bound / lo)
  refine ⟨n, ?_⟩
  have lower := Finset.sum_le_sum (s := Finset.range n) (fun j _ => twist j)
  rw [return_shear a P start iterate]
  change bound < ∑ j ∈ Finset.range n, a j
  apply lt_of_lt_of_le _ lower
  simpa using (div_lt_iff₀ positive).mp hn

/-- A common gyroperiod removes every constant coefficient of a finite
exponential polynomial after continuation of the identity in time. -/
theorem period_separates_slope {ι : Type*} (band : Finset ι) (A C : ι → ℂ)
    (mode : ι → ℝ → ℂ) {T : ℝ} (period : T ≠ 0)
    (periodic : ∀ i t, mode i (t + T) = mode i t)
    (identity : ∀ t : ℝ, ∑ i ∈ band, (A i + (t : ℂ) * C i) * mode i t = 0) (t : ℝ) :
    ∑ i ∈ band, C i * mode i t = 0 := by
  have shifted := identity (t + T)
  simp_rw [periodic, Complex.ofReal_add] at shifted
  have factor : (T : ℂ) * ∑ i ∈ band, C i * mode i t = 0 := by
    calc
      _ = (∑ i ∈ band, (A i + ((t : ℂ) + T) * C i) * mode i t) -
          ∑ i ∈ band, (A i + (t : ℂ) * C i) * mode i t := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [shifted, identity t, sub_self]
  exact (mul_eq_zero.mp factor).resolve_left (by exact_mod_cast period)

/-- A homogeneous quadratic vanishing on the equator normal to the third
axis is divisible by the third coordinate. Applied separately to real
and imaginary parts, this eliminates every nonzonal higher harmonic. -/
theorem equator_factor {A B C D E F : ℝ}
    (equator : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      A * x ^ 2 + 2 * B * x * y + C * y ^ 2 = 0) (x y z : ℝ) :
    A * x ^ 2 + 2 * B * x * y + C * y ^ 2 + 2 * D * x * z + 2 * E * y * z + F * z ^ 2 =
      z * (2 * D * x + 2 * E * y + F * z) := by
  have xdir := equator 1 0 (by norm_num)
  have ydir := equator 0 1 (by norm_num)
  have diag := equator (3 / 5) (4 / 5) (by norm_num)
  have ha : A = 0 := by linarith
  have hb : B = 0 := by linarith
  have hc : C = 0 := by linarith
  rw [ha, hb, hc]
  ring

end PlasmaLean.Design.OddAngularRigidity
