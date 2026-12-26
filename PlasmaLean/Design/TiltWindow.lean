/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Stability.CylinderInterfaceGap
import Mathlib.Tactic

/-! # Fixed-pressure cylindrical tilt and liner-clearance windows

The guide is 5 T and the exterior trace has prescribed total strength.
The destabilizing magnetic curvature term is included. The core and vacuum
Fourier lower bounds are the dual Neumann tests for the ideal cylinder.
No curved-domain or kinetic stability implication is assumed. -/

public section
noncomputable section
namespace PlasmaLean.Design.TiltWindow

/-- Retaining the `m+1` in the solid-cylinder impedance improves the
denominator uniformly to `1 + t*u²/4` after rescaling the axial wave number. -/
theorem solid_reduction {m e t u : ℝ} (hm : 1 ≤ m) (he : 0 < e) (ht : 0 ≤ t) :
    u ^ 2 / (e * (1 + t * u ^ 2 / 4)) ≤
      u ^ 2 / (e * (1 / m + t * u ^ 2 / (2 * (m + 1)))) := by
  have hm₀ : 0 < m := by linarith
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ he.le
  have h₁ : 1 / m ≤ 1 := (div_le_iff₀ hm₀).mpr (by simpa using hm)
  have h₂ : t * u ^ 2 / (2 * (m + 1)) ≤ t * u ^ 2 / 4 := by
    gcongr
    linarith
  linarith

/-- Weighted Cauchy inequality for competing plasma and vacuum normal
fluxes, including a zero vacuum coupling at resonance. -/
theorem split_flux (u : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (a + b) ≤ u ^ 2 / a + (1 - u) ^ 2 / b := by
  have hab : 0 < a + b := by positivity
  field_simp
  nlinarith only [sq_nonneg (b*u - a*(1-u))]

/-- Uniform spring coefficient in units of meridional field squared.
`u` is the ratio of the wave number to its vacuum-resonant value. -/
theorem nonaxisymmetric_floor {e t l D u core outer budget : ℝ}
    (he : 0 < e) (ht : 0 ≤ t) (hl : 0 < l) (hD : 0 ≤ D) (hu : 0 ≤ u)
    (cost : e * (1 + t / 4) + l + t * D ≤ budget)
    (solid : u ^ 2 / (e * (1 + t * u ^ 2 / 4)) ≤ core)
    (annulus : (1 - u) ^ 2 / (l + t * u ^ 2 * D) ≤ outer) :
    1 / budget - 1 ≤ core + outer - 1 := by
  have corepos : 0 < e * (1 + t * u ^ 2 / 4) := by positivity
  have vacpos : 0 < l + t * u ^ 2 * D := by positivity
  have budgetpos : 0 < budget := lt_of_lt_of_le (by positivity) cost
  rcases le_total u 1 with low | high
  · have u₂ : u ^ 2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr low) (by linarith : 0 ≤ 1 + u)]
    have A : e * (1 + t * u ^ 2 / 4) ≤ e * (1 + t / 4) := by
      gcongr
      simpa using mul_le_mul_of_nonneg_left u₂ ht
    have B : l + t * u ^ 2 * D ≤ l + t * D := by
      gcongr
      simpa using mul_le_mul_of_nonneg_left u₂ ht
    have lower := split_flux u corepos vacpos
    have hsum : e * (1 + t * u ^ 2 / 4) + (l + t * u ^ 2 * D) ≤ budget := by linarith
    have base := one_div_le_one_div_of_le (add_pos corepos vacpos) hsum
    linarith
  · have u₂ : 1 ≤ u ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr high) (by linarith : 0 ≤ 1 + u)]
    have bound : e * (1 + t / 4) ≤ budget := by linarith only [cost, hl, mul_nonneg ht hD]
    have cross : e * (1 + t * u ^ 2 / 4) ≤ u ^ 2 * budget := by
      nlinarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg u),
        mul_le_mul_of_nonneg_left u₂ he.le]
    have base : 1 / budget ≤ u ^ 2 / (e * (1 + t * u ^ 2 / 4)) := by
      exact (div_le_div_iff₀ budgetpos corepos).mpr (by linarith only [cross])
    have outerpos := (div_nonneg (sq_nonneg _) vacpos.le).trans annulus
    linarith

/-- The budget increases with the wall radius. At prescribed exterior
strength the coupled axial-field term decreases with the tilt squared. -/
theorem wall_budget_envelope {S t l u h H : ℝ} (Smax : S ≤ 26.21)
    (tl : 0 ≤ l) (lo : l ≤ t) (hi : t ≤ u) (wall : 1 ≤ h) (outer : h ≤ H) :
    S / 25 * ((1 + t / 4) / (1 + t)) + Real.log h + t * ((h ^ 2 - 1) / 2) ≤
      26.21 / 25 * ((1 + l / 4) / (1 + l)) + (H - 1) + u * ((H ^ 2 - 1) / 2) := by
  have tp : 0 ≤ t := tl.trans lo
  have rat : (1+t/4)/(1+t) ≤ (1+l/4)/(1+l) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [lo]
  have ratio := mul_le_mul (by linarith only [Smax] : S / 25 ≤ 26.21 / 25) rat
    (by positivity) (by norm_num)
  have hp : 0 ≤ h := by linarith
  have h₂ := (sq_le_sq₀ hp (hp.trans outer)).mpr outer
  have h₁ := (sq_le_sq₀ (by norm_num : 0 ≤ (1 : ℝ)) hp).mpr wall
  have log := Real.log_le_sub_one_of_pos (by linarith : 0 < h)
  have collar := mul_le_mul hi (by linarith only [h₂] : (h^2-1)/2 ≤ (H^2-1)/2)
    (by linarith only [h₁] : 0 ≤ (h^2-1)/2) (tp.trans hi)
  linarith only [ratio, log, collar, outer]

/-- At squared cell rotation 1/6, the 19 mm fixed physical gap is within
the sufficient energy budget throughout the prescribed minor-radius band. -/
theorem nineteen_mm_budget {A S g : ℝ} (a : 0.68 ≤ A) (b : A ≤ 0.70)
    (sm : S ≤ 26.21) (gap : 0 ≤ g) (cap : g ≤ 0.019) :
    let t := A ^ 2 / 6
    let h := 1 + g / (4 * A)
    S / 25 * ((1 + t / 4) / (1 + t)) + Real.log h + t * ((h ^ 2 - 1)/2) ≤ 3999/4000 := by
  have ap : 0 < A := by linarith
  have h := wall_budget_envelope (t := A^2/6) (l := 0.68^2/6) (u := 0.70^2/6)
    (h := 1 + g/(4*A)) (H := 1.007) sm (by norm_num)
    (by gcongr) (by gcongr)
    (by have := div_nonneg gap (show 0 ≤ 4*A by positivity); linarith)
    (by have hi : g/(4*A) ≤ 0.007 := (div_le_iff₀ (by positivity)).mpr (by linarith); linarith)
  exact h.trans (by norm_num)

/-- Squared cell rotation 3/20 admits the same energy margin with a
5 mm physical gap throughout the nominal radius band. -/
theorem five_mm_budget {A S g : ℝ} (a : 0.68 ≤ A) (b : A ≤ 0.70)
    (sm : S ≤ 26.21) (gap : 0 ≤ g) (cap : g ≤ 0.005) :
    let t := A ^ 2 * (3/20)
    let h := 1 + g / (4*A)
    S / 25 * ((1+t/4)/(1+t)) + Real.log h + t * ((h^2-1)/2) ≤ 3999/4000 := by
  have ap : 0 < A := by linarith
  have h := wall_budget_envelope (t := A^2*(3/20)) (l := 0.68^2*(3/20)) (u := 0.70^2*(3/20))
    (h := 1 + g/(4*A)) (H := 1.002) sm (by norm_num)
    (by gcongr) (by gcongr)
    (by have := div_nonneg gap (show 0 ≤ 4*A by positivity); linarith)
    (by have hi : g/(4*A) ≤ 0.002 := (div_le_iff₀ (by positivity)).mpr (by linarith); linarith)
  exact h.trans (by norm_num)

/-- The meridional field squared stays between 1.6 and 2 tesla squared
on both selected radius and tilt ranges. -/
theorem meridional_strength {S t : ℝ} (low : 26.20 ≤ S) (high : S ≤ 26.21)
    (tl : 0.06936 ≤ t) (th : t ≤ 0.082) : 1.6 ≤ S*t/(1+t) ∧ S*t/(1+t) < 2 := by
  have tp : 0 ≤ t := by linarith
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right low tp, tl]
  · apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right high tp, th]

/-- The energy budget yields a uniform per-mode physical spring
coefficient in tesla squared after multiplication by `μ₀ a`. -/
theorem physical_floor {vSq F : ℝ} (strength : 1.6 ≤ vSq)
    (spring : vSq * (1 / (3999 / 4000) - 1) ≤ F) : 0.0004 ≤ F := by
  linarith only [strength, spring]

/-- Both nominal cylindrical windows give the physical trace coefficient
for every helical Fourier mode directly from its two Neumann test bounds. -/
theorem nominal_helical_floor {A S g t h e m u core outer F : ℝ}
    (lo : 0.68 ≤ A) (hi : A ≤ 0.70) (slo : 26.20 ≤ S) (shi : S ≤ 26.21)
    (gap : 0 < g) (wall : h = 1 + g / (4 * A)) (axial : e = S / (25 * (1 + t)))
    (branch : (t = A ^ 2 / 6 ∧ g ≤ 0.019) ∨ (t = A ^ 2 * (3 / 20) ∧ g ≤ 0.005))
    (mode : 1 ≤ m) (wave : 0 ≤ u)
    (solid : u ^ 2 / (e * (1 / m + t * u ^ 2 / (2 * (m + 1)))) ≤ core)
    (vacuum : (1 - u) ^ 2 / (Real.log h + t * u ^ 2 * ((h ^ 2 - 1) / 2)) ≤ outer)
    (energy : (S * t / (1 + t)) * (core + outer - 1) ≤ F) : 0.0004 ≤ F := by
  have ap : 0 < A := by linarith
  have h₁ : 1 < h := by rw [wall]; linarith only [div_pos gap (show 0 < 4*A by positivity)]
  have bounds : 0.06936 ≤ t ∧ t ≤ 0.082 := by
    have A₁ := (sq_le_sq₀ (by norm_num : 0 ≤ (0.68 : ℝ)) ap.le).mpr lo
    have A₂ := (sq_le_sq₀ ap.le (by norm_num : 0 ≤ (0.70 : ℝ))).mpr hi
    rcases branch with ⟨r, _⟩ | ⟨r, _⟩ <;> constructor <;> linarith
  have tp : 0 ≤ t := by linarith [bounds.1]
  have ep : 0 < e := by rw [axial]; exact div_pos (by linarith) (by positivity)
  have numer : e * (1 + t / 4) = S / 25 * ((1 + t / 4) / (1 + t)) := by
    rw [axial]
    field_simp [show 1 + t ≠ 0 by positivity]
  have cost : e * (1 + t / 4) + Real.log h + t * ((h ^ 2 - 1) / 2) ≤ 3999 / 4000 := by
    rw [numer, wall]
    rcases branch with ⟨r, cap⟩ | ⟨r, cap⟩
    · rw [r]
      exact nineteen_mm_budget lo hi shi gap.le cap
    · rw [r]
      exact five_mm_budget lo hi shi gap.le cap
  have Dpos : 0 ≤ (h ^ 2 - 1) / 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁.le) (show 0 ≤ h+1 by linarith)]
  have base := nonaxisymmetric_floor ep tp (Real.log_pos h₁) Dpos wave cost
    ((solid_reduction mode ep tp).trans solid) vacuum
  have strength := (meridional_strength slo shi bounds.1 bounds.2).1
  exact physical_floor strength ((mul_le_mul_of_nonneg_left base (by linarith)).trans energy)

/-- For axial modes including the fixed-flux spatial mean, the solid
disk contributes at least 2B₀². Gas compression and vacuum flux energies
can only increase the result. -/
theorem axisymmetric_floor {vSq core gas vacuum : ℝ} (v : vSq ≤ 2)
    (solid : 50 ≤ core) (compress : 0 ≤ gas) (outer : 0 ≤ vacuum) :
    48 ≤ core + gas + vacuum - vSq := by linarith

/-- The high-frequency positive part controls the sum of axial and
meridional wave numbers using the two nonparallel fields. -/
theorem high_symbol {m k z v : ℝ} (mag : 1.6 ≤ v ^ 2) (ax : z ^ 2 ≤ 25) :
    0.38 * (m+k)^2 ≤ 25*k^2 + (m*v-k*z)^2 := by
  have bound := mul_le_mul_of_nonneg_left mag (sq_nonneg m)
  have upper := mul_le_mul_of_nonneg_left ax (sq_nonneg k)
  nlinarith only [bound, upper, sq_nonneg (m*v-2*k*z), sq_nonneg (m-k),
    sq_nonneg (m*v-k*z), sq_nonneg k]

/-- The positive floor and the linearly growing symbol combine to give
an axial-period-independent half-derivative interface estimate. -/
theorem helical_trace_gap {m k z v F : ℝ}
    (mag : 1.6 ≤ v ^ 2) (cap : v ^ 2 ≤ 2) (ax : z ^ 2 ≤ 25) (floor : 0.0004 ≤ F)
    (high : (25 * k ^ 2 + (m * v - k * z) ^ 2) / (m + k) - v ^ 2 ≤ F) :
    0.00004 * (1 + m + k) ≤ F := by
  by_cases small : m+k ≤ 9
  · linarith only [small, floor]
  have pos : 0 < m+k := by linarith
  have symb : 0.38*(m+k) ≤ (25*k^2 + (m*v-k*z)^2)/(m+k) := by
    apply (le_div_iff₀ pos).mpr
    nlinarith only [high_symbol (m := m) (k := k) mag ax]
  linarith only [symb, high, cap, small]

/-- The axisymmetric core multipliers also give the same interface
weight for every axial period, including its constant Fourier mode. -/
theorem axial_trace_gap {k F : ℝ} (meanFloor : 48 ≤ F) (high : 25 * k - 2 ≤ F) :
    0.00004 * (1+k) ≤ F := by linarith

end PlasmaLean.Design.TiltWindow
