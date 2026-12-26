/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Equilibrium.WallVirial
public import PlasmaLean.Theory.Fields.Subharmonic
public import PlasmaLean.Design.HelicalPressureMatching
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Stress transmitted by a vacuum annulus with a measured winding

The Gram identity tests arbitrary weakly balanced core fields. A bounded
error in the full-device winding produces a small period error; its linear
wall work is suppressed by orthogonality of the limiting harmonic fields.
-/

public section
noncomputable section
namespace PlasmaLean.Design.MarkedVacuumStress

open MeasureTheory Equilibrium.WallVirial

variable {X : Type*} [MeasurableSpace X] {vol : Measure X} {μ : ℝ}
variable {p q : X → ℝ} {B H : X → Vec3} {W : Fin 3 → Fin 3 → ℝ}

private theorem diagonal (bal : AffineBalance vol μ p B W) (i : Fin 3) :
    μ * (∫ x, p x ∂vol) + (∫ x, squareStrength (B x) ∂vol) / 2 -
      (∫ x, B x i ^ 2 ∂vol) = μ * W i i := by
  have hS : Integrable (fun x => squareStrength (B x)) vol :=
    ((bal.field 0).integrable_sq.add (bal.field 1).integrable_sq).add (bal.field 2).integrable_sq
  have h := bal.test i i
  simp only [stress, ite_true, ← sq] at h
  have hsum : Integrable (fun x => μ * p x + squareStrength (B x) / 2) vol :=
    (bal.pressure.const_mul μ).add (hS.div_const 2)
  rw [integral_sub hsum (bal.field i).integrable_sq,
    integral_add (bal.pressure.const_mul μ) (hS.div_const 2), integral_div,
    integral_const_mul] at h
  exact h

/-- Identical transmitted traction moments fix the entire magnetic Gram
matrix. No flux, current or symmetry of the trial interior is assumed. -/
theorem matched_gram (core : AffineBalance vol μ p B W) (ref : AffineBalance vol μ q H W)
    (i j : Fin 3) :
    (∫ x, B x i * B x j ∂vol) =
      (∫ x, H x i * H x j ∂vol) - if i = j then 2 * μ * (∫ x, p x - q x ∂vol) else 0 := by
  by_cases same : i = j
  · subst j
    simp only [ite_true, ← sq]
    rw [integral_sub core.pressure ref.pressure]
    linarith only [core.full, ref.full, diagonal core i, diagonal ref i]
  · simpa [same] using (core.shear same).trans (ref.shear same).symm

/-- N-313's matched-period comparison, propagated through the geometric
horizontal moment. N is the number of cells, K bounds the wall lever / N.
The cross describes the mixed field trace and GG the squared poloidal field. -/
theorem tolerant_wall_work {d c N opening tol speed h g C K cross GG work : ℝ}
    (hN : 0 < N) (ht : 0 ≤ tol) (hK : 0 ≤ K) (hc : 0 ≤ cross) (hg : 0 ≤ GG)
    (cost : |d| * (N * opening) ≤ tol * speed) (clock : speed ≤ |c| * h + |d| * g)
    (den : 0 < N * opening - tol * g)
    (slope : tol * |c| * h / (N * opening - tol * g) ≤ C * tol / N)
    (traceBound : work ≤ K * N * (|c| * |d| * cross + d ^ 2 * GG / 2)) :
    work ≤ K * (|c| * C * tol * cross + (C * tol) ^ 2 * GG / (2 * N)) := by
  have hD := (HelicalPressureMatching.relative_period_tolerance ht cost clock den).trans slope
  have hsq := pow_le_pow_left₀ (abs_nonneg d) hD 2
  rw [sq_abs] at hsq
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (abs_nonneg c)) hc
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hg)
    (by norm_num : 0 ≤ (2 : ℝ))
  calc
    _ ≤ _ := traceBound
    _ ≤ K * N * (|c| * (C * tol / N) * cross + (C * tol / N) ^ 2 * GG / 2) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (mul_nonneg hK hN.le)
    _ = _ := by field_simp

/-- Differentiating the homogeneous radial Bessel equation and multiplying
one differentiated solution by c adds this commutator to the two-point
normal mismatch. Here y=k', u=U', P and Q are the derivative ODE coefficients. -/
theorem derivative_mode_operator {y y₁ y₂ u u₁ u₂ c c₁ c₂ P Q : ℝ}
    (hy : y₂ + P * y₁ - Q * y = 0) (hu : u₂ + P * u₁ - Q * u = 0) :
    (y₂ + c₂ * u + 2 * c₁ * u₁ + c * u₂) + P * (y₁ + c₁ * u + c * u₁) - Q * (y + c * u) =
      (c₂ + P * c₁) * u + 2 * c₁ * u₁ := by linear_combination hy + c * hu

/-- The commutator has strictly negative sign on positive Bessel modes with
j≥2. The slope and curvature inputs follow termwise from the positive series. -/
theorem normal_mode_forcing {r c L dL u du : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hL : 0 < L) (hdL : dL < 0) (hu : 0 < u) (curvature : u / r ≤ du) :
    4 * c / r * ((1 / r + dL / (2 * L)) * u - du) < 0 := by
  apply mul_neg_of_pos_of_neg (by positivity)
  have neg := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hdL (by positivity : 0 < 2*L)) hu
  rw [add_mul, show 1 / r * u = u / r by ring]
  linarith only [neg, curvature]

/-- Strict positivity between two zeros of a negatively forced scalar
Sturm equation with positive zeroth-order coefficient. -/
theorem intermediate_normal_positive {m P Q : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Set.Ioo a b) (cont : ContinuousOn m (Set.Icc a b))
    (left : m a = 0) (right : m b = 0) (positive : ∀ r ∈ Set.Ioo a b, 0 < Q r)
    (ode : ∀ r ∈ Set.Ioo a b, deriv (deriv m) r + P r * deriv m r - Q r * m r < 0) :
    0 < m x := by
  by_contra! bad
  have closed := Set.Ioo_subset_Icc_self hx
  obtain ⟨z, hz, minz⟩ := isCompact_Icc.exists_isMinOn ⟨x, closed⟩ cont
  have existsMin : ∃ t ∈ Set.Ioo a b, IsMinOn m (Set.Icc a b) t ∧ m t ≤ 0 := by
    by_cases inside : z ∈ Set.Ioo a b
    · exact ⟨z, inside, minz, (isMinOn_iff.mp minz x closed).trans bad⟩
    · have eq : z = a ∨ z = b := by
        by_contra! h
        exact inside ⟨lt_of_le_of_ne hz.1 h.1.symm, lt_of_le_of_ne hz.2 h.2⟩
      have zero : m z = 0 := eq.elim (fun h => h ▸ left) (fun h => h ▸ right)
      exact ⟨x, hx, isMinOn_iff.mpr fun r hr => by
        linarith only [bad, zero, isMinOn_iff.mp minz r hr], bad⟩
  obtain ⟨t, ht, hmin, hval⟩ := existsMin
  have near := Icc_mem_nhds ht.1 ht.2
  have hm := hmin.isLocalMin near
  have hn := Vacuum.deriv_deriv_nonpos_of_isLocalMax hm.neg
    ((cont.continuousAt near).neg)
  have hh : 0 ≤ deriv (deriv m) t := by simpa [deriv.neg] using hn
  have force := ode t ht
  rw [hm.deriv_eq_zero, mul_zero, add_zero] at force
  linarith only [force, hh, mul_nonpos_of_nonneg_of_nonpos (positive t ht).le hval]

/-- A single transverse reading detects the second harmonic period. The
reading may be a pointwise normal component or a normalized Fourier test. -/
theorem transverse_readout_bounds_period {d response error floor : ℝ}
    (positive : 0 < floor) (detects : floor ≤ |response|)
    (observed : |d * response| ≤ error) : |d| ≤ error / floor := by
  apply (le_div_iff₀ positive).mpr
  rw [abs_mul] at observed
  exact (mul_le_mul_of_nonneg_left detects (abs_nonneg d)).trans observed

/-- The spectral trace bound on relative magnetic cut flux. In the eigenframe,
each bᵢ is an actual component pairing, bounded by its L² Cauchy inequality.
Flux ratio times total reference energy is their sum. -/
theorem spectral_flux {f : Fin 3 → ℝ} {b : Fin 3 → ℝ} {δ flux : ℝ}
    (eig : ∀ i, 0 ≤ f i) (psd : ∀ i, 0 ≤ f i - δ)
    (pair : ∀ i, |b i| ≤ Real.sqrt (f i) * Real.sqrt (f i - δ))
    (fluxPair : flux * (∑ i, f i) = ∑ i, b i) :
    |flux| * (∑ i, f i) ≤ ∑ i, Real.sqrt (f i) * Real.sqrt (f i - δ) ∧
      (∑ i, Real.sqrt (f i) * Real.sqrt (f i - δ)) ≤
        Real.sqrt (∑ i, f i) * Real.sqrt ((∑ i, f i) - 3 * δ) := by
  constructor
  · calc
      _ = |flux * ∑ i, f i| := by rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun i _ => eig i)]
      _ = |∑ i, b i| := congrArg abs fluxPair
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => pair i
  · simpa [Finset.sum_sub_distrib] using Real.sum_sqrt_mul_sqrt_le Finset.univ eig psd

/-- The 77 percent hot volume test in SI units. The required horizontal
traction mismatch is in pascals and the reference vertical RMS is in teslas. -/
theorem nominal_mark_work {mean μ vert work : ℝ}
    (hot : 0.77 * 480652.9902 - 0.0003204353268 ≤ mean)
    (hμ : 1.25e-6 ≤ μ) (vertical : vert ≤ 0.1 ^ 2)
    (static : 2 * μ * mean ≤ vert + μ * work) : 732200 < work := by
  by_contra! bad
  have hdiff : 8000.1 < 2 * mean - work := by linarith
  have low := mul_lt_mul_of_pos_left hdiff (by linarith : 0 < μ)
  nlinarith only [static, vertical, low,
    mul_le_mul_of_nonneg_right hμ (by norm_num : (0:ℝ) ≤ 8000.1)]

/-- Even before the separate vertical exclusion, the energy/cut relation
requires a flux reduction exceeding 5.6 percent at this thermal fraction. -/
theorem nominal_flux_deficit {μ mean energy ratio : ℝ} (hμ : 1.25e-6 ≤ μ)
    (hot : 370100 ≤ mean) (hE : 0 < energy) (cap : energy ≤ 5.01 ^ 2)
    (variance : ratio ^ 2 * energy ≤ energy - 6 * μ * mean) : |ratio| < 0.944 := by
  by_contra! bad
  have hr := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.944) bad 2
  rw [sq_abs] at hr
  have price := mul_le_mul hμ hot (by norm_num : (0:ℝ) ≤ 370100) (by linarith : 0 ≤ μ)
  have hcap := mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 1 - 0.944 ^ 2)
  nlinarith only [price, variance, hcap, mul_le_mul_of_nonneg_right hr hE.le]

end PlasmaLean.Design.MarkedVacuumStress
