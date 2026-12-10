/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.GyrotropicWallCompatibility
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic

/-!
# Equal-strength wall points and spatially local collision laws

The two points are joined through a magnetic-strength sublevel on one
equipotential of the original harmonic field. All species and all pitches
therefore enter the two local source evaluations with matching distributions.
-/

public section
noncomputable section
namespace PlasmaLean.Design.PairedGrazingWall

open Set Filter MeasureTheory Polynomial Contract Fields
open scoped Topology

/-- Every normalized pitch admissible at an endpoint lifts along the whole
arc joining the equal-strength pair. -/
theorem pitch_on_sublevel {s endpoint z radius : ℝ} (positive : 0 ≤ s)
    (sub : s ≤ endpoint) (angle : |z| * endpoint < radius) : |z * s| < radius := by
  rw [abs_mul, abs_of_nonneg positive]
  exact (mul_le_mul_of_nonneg_left sub (abs_nonneg z)).trans_lt angle

/-- A common signed source, also when nonzero, cancels in the two traced
equations. Only the difference of their remaining geometric coefficients
multiplies the pitch derivative. -/
theorem paired_equations {common source a b gradient : ℝ}
    (left : common + a * gradient = source) (right : common + b * gradient = source) :
    (a - b) * gradient = 0 := by linarith

/-- A polynomial multiplier that is nonzero at one test value forces the
continuous pitch derivative to vanish on the full physical interval,
including exceptional roots. The test value can be outside this interval. -/
theorem eliminate_pitch {A : ℝ[X]} {D : ℝ → ℝ} {lo hi probe : ℝ}
    (nonzero : A.eval probe ≠ 0) (continuous : ContinuousOn D (Ioo lo hi))
    (killed : ∀ z ∈ Ioo lo hi, A.eval z * D z = 0) : ∀ z ∈ Ioo lo hi, D z = 0 := by
  intro z hz
  by_contra nz
  have here := (continuous z hz).continuousAt (isOpen_Ioo.mem_nhds hz)
  have roots : {x | A.IsRoot x} ∈ 𝓝 z := by
    filter_upwards [isOpen_Ioo.mem_nhds hz, here.eventually_ne nz] with x hx hdx
    exact (mul_eq_zero.mp (killed x hx)).resolve_right hdx
  have zero := A.eq_zero_of_infinite_isRoot (infinite_of_mem_nhds z roots)
  simp [zero] at nonzero

/-- Integrate the lifted transverse kinetic derivative between the two
points of the same magnetic level. Only an interior derivative is needed. -/
theorem equal_on_arc {f : ℝ → ℝ} {a b : ℝ} (order : a < b)
    (cont : ContinuousOn f (Icc a b)) (zero : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  obtain ⟨x, hx, slope⟩ := exists_deriv_eq_slope f order cont
    (fun y hy => (zero y hy).differentiableAt.differentiableWithinAt)
  rw [(zero x hx).deriv] at slope
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp slope.symm).resolve_right (sub_ne_zero.mpr order.ne'))

/-- The two reduced kinetic equations on one physical pitch shell imply
that the full boundary trace is constant in pitch. The source function
can have arbitrary nonzero dependence on the pitch. -/
theorem isotropy_of_paired_grazing {a r lq rq ld rd : ℝ} (pitch : 0 < a)
    (gap : r ^ 2 * (lq - rq) - r ^ 2 * (ld - rd) ≠ 0)
    (F D common source : ℝ → ℝ) (cont : ContinuousOn D (Ioo (-a) a))
    (der : ∀ z ∈ Ioo (-a) a, HasDerivAt F (D z) z)
    (left : ∀ z ∈ Ioo (-a) a, common z + (r ^ 2 * lq - z ^ 2 * ld) * D z = source z)
    (right : ∀ z ∈ Ioo (-a) a, common z + (r ^ 2 * rq - z ^ 2 * rd) * D z = source z) :
    EqOn F (fun _ => F 0) (Ioo (-a) a) := by
  let P : ℝ[X] := C (r ^ 2 * (lq - rq)) - X ^ 2 * C (ld - rd)
  have at_probe : P.eval r ≠ 0 := by simpa [P] using gap
  have kills (z : ℝ) (hz : z ∈ Ioo (-a) a) : P.eval z * D z = 0 := by
    have h := paired_equations (left z hz) (right z hz)
    simp only [P, eval_sub, eval_C, eval_mul, eval_pow, eval_X]
    linear_combination h
  have zero := eliminate_pitch at_probe cont kills
  apply GyrotropicWallCompatibility.constant_on_pitch_shell pitch
  intro z hz
  simpa [zero z hz] using der z hz


/-- At the remote test pitch z=r the coefficient difference is governed by
the signed axial derivative of field strength with an explicit error. -/
theorem opposite_axial_signs {first second base leftErr rightErr : ℝ}
    (pos : 0 < base) (left : first < -9 * base) (right : 9 * base < second)
    (lerr : |leftErr| ≤ base) (rerr : |rightErr| ≤ base) :
    (-first + leftErr) - (-second + rightErr) ≠ 0 := by
  have := (abs_le.mp lerr).1
  have := (abs_le.mp rerr).2
  linarith

/-- Convert the fixed angular rectangle to a physical wall area. The
normalized wall-area density is within one percent on the weak family. -/
theorem patch_area {area : ℝ} (jacobian : 0.99 * (2 * 0.002) * (0.48 - 0.37) /
    (4 * (22 / 7 : ℝ) ^ 2) ≤ area) : 0.000011 < area := by
  norm_num at jacobian
  linarith

/-- An aperture-wide incidence bound obtained from a partial isotropy
measurement. Outside the measured patch only nonnegative power is needed. -/
theorem patch_incidence {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {patch : Set X} (meas : MeasurableSet patch) (area : 0.000011 < ν.real patch)
    (Q : X → ℝ) (intg : Integrable Q ν) (pos : ∀ᵐ x ∂ν, 0 ≤ Q x)
    (high : ∀ᵐ x ∂ν, x ∈ patch → 104000000 ≤ Q x) : 1144 < ∫ x, Q x ∂ν := by
  have est : ∀ᵐ x ∂ν, patch.indicator (fun _ => (104000000 : ℝ)) x ≤ Q x := by
    filter_upwards [pos, high] with x hx hh
    by_cases h : x ∈ patch
    · simpa [h] using hh h
    · simpa [h] using hx
  have lower := integral_mono_ae ((integrable_const _).indicator meas) intg est
  rw [integral_indicator meas, setIntegral_const, smul_eq_mul] at lower
  linarith only [area, lower]

/-- A single operating readout on this aperture excludes the native pulse
performance on a connected vacuum scalar equilibrium. Wall stresses elsewhere
are free of any scalar-to-normal ratio constraint. -/
theorem no_pulse_on_patch {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {Ω : Set Space} {H : Space → Space} {p : Space → ℝ} {μ r t : ℝ}
    {V : NNReal} {h : PulseHistory 1.5} {core : Space}
    (vac : Vacuum.VacuumField Ω H) (conn : IsPreconnected Ω) (inside : core ∈ Ω)
    (hr : r ∈ Icc (0 : ℝ) 0.60) (ht : t ∈ Icc (0 : ℝ) 1.5)
    (hot : BurnEquilibriumDistance.profilePressure h r t ≤ p core)
    (wall : X → HarmonicPulseWallExclusion.WallMoments) (position : X → Space)
    {patch : Set X} (meas : MeasurableSet patch) (area : 0.000011 < ν.real patch)
    (boundary : ∀ᵐ x ∂ν, x ∈ patch → position x ∈ closure Ω)
    (trace : ∀ᵐ x ∂ν, x ∈ patch → Tendsto p (𝓝[Ω] (position x)) (𝓝 (wall x).scalar))
    (iso : ∀ᵐ x ∂ν, x ∈ patch → (wall x).scalar = (wall x).normal)
    (positive : ∀ᵐ x ∂ν, 0 ≤ (wall x).gross) (intg : Integrable (fun x => (wall x).gross) ν)
    (monitor : (∫ x, (wall x).gross ∂ν) ≤ h.wallHeatFlux t) :
    ¬ (VacuumPressure.BalanceOn μ H p Ω ∧
      FinitePulsePerformance (ProtectedPulsePerformance.operatingPoint V) h) := by
  rintro ⟨bal, met⟩
  have floor := (BurnEquilibriumDistance.core_profile_pressure met hr ht).trans hot
  have bound : ∀ᵐ x ∂ν, x ∈ patch → 104000000 ≤ (wall x).gross := by
    filter_upwards [boundary, trace, iso] with x hx ht' hi inPatch
    have eq := HarmonicPulseWallExclusion.pressure_at_wall (hx inPatch) (ht' inPatch)
      (fun y hy => bal.pressure_eq_of_vacuum vac conn hy inside)
    exact (GyrotropicWallCompatibility.isotropic_operating_readout _ (hi inPatch)
      (floor.trans_eq eq.symm)).le
  have power := (patch_incidence meas area _ intg positive bound).trans_le monitor
  have cap := ((met.maintained.2.wall t ht).2).2
  change h.wallHeatFlux t ≤ 600 at cap
  linarith only [power, cap]

end PlasmaLean.Design.PairedGrazingWall
