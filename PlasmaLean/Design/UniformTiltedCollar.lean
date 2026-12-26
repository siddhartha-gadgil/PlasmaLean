/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.FixedGuideTiltedSheet
public import PlasmaLean.Design.HelicalTrialTilt
public import PlasmaLean.Design.ThermalTailAccess
public import PlasmaLean.Theory.Contract.FinitePulse

/-!
# Uniform continuation and the zero-character energy estimate

These results isolate the estimates used to turn a stable straight tilted sheet
into a fixed-clearance branch on increasingly long curved devices. The analytic
continuation, KAM steps and compactness proof are given in the companion note.
-/

public section
noncomputable section
namespace PlasmaLean.Design.UniformTiltedCollar

open Filter
open scoped Topology

/-- At most O(ε⁻²) cells are traversed. A per-cell error of size ε^(5/2)
therefore vanishes over the full toroidal turn, up to a bounded Grönwall factor. -/
theorem full_turn_error {ε count budget one total growth : ℝ}
    (steps : count * ε ^ 2 ≤ budget) (hc : 0 ≤ count)
    (hg : 0 ≤ growth) (localError : one ≤ ε ^ 2 * Real.sqrt ε)
    (accum : total ≤ growth * (count * one)) :
    total ≤ growth * (budget * Real.sqrt ε) := by
  apply accum.trans
  apply mul_le_mul_of_nonneg_left _ hg
  calc
    count * one ≤ count * (ε ^ 2 * Real.sqrt ε) := mul_le_mul_of_nonneg_left localError hc
    _ = (count * ε ^ 2) * Real.sqrt ε := by ring
    _ ≤ budget * Real.sqrt ε := mul_le_mul_of_nonneg_right steps (Real.sqrt_nonneg _)

/-- Stokes' weak boundary equation tested by the axial character. Division
by its nonzero frequency retains flux control when that frequency tends to zero. -/
theorem normalized_axial_flux {q meanVac meanSheet : ℝ} (hq : q ≠ 0)
    (weakEq : q * meanVac = q * meanSheet) : meanVac = meanSheet :=
  mul_left_cancel₀ hq weakEq

/-- Direct lower bound on vacuum energy in the zero Fourier sector obtained
as a limit of nontrivial characters. The annular volume is divided by the
sheet area times its radius. -/
theorem axial_mode_gap {vol axialSq meridSq vac mass : ℝ}
    (hv : 0 < vol) (thin : vol ≤ 0.01)
    (hz : 24 ≤ axialSq) (hθ : meridSq ≤ 2)
    (hm : 0 ≤ mass) (flux : axialSq * mass ≤ vol * vac) :
    mass ≤ vac - meridSq * mass := by
  have hvac : 0 ≤ vac := by
    by_contra! hn
    have := mul_neg_of_pos_of_neg hv hn
    nlinarith [mul_nonneg (show 0 ≤ axialSq by linarith) hm]
  nlinarith only [flux, mul_le_mul_of_nonneg_right hz hm,
    mul_le_mul_of_nonneg_right hθ hm, mul_le_mul_of_nonneg_right thin hvac, hm]

/-- For the exactly periodic sector a constant interface displacement is
controlled by core compression at the nominal pressure and alternative tilt. -/
theorem compression_margin {μ meridSq : ℝ} (hμ : 1.256e-6 ≤ μ)
    (hθ : meridSq ≤ 2) :
    0.012 < 2 * (5/3 : ℝ) * μ * 480652.9902 - meridSq := by linarith

/-- The two zero-wave-number estimates use the same alternate-tilt equilibrium.
For a genuinely periodic displacement use compression. For a limiting
nontrivial character use the vacuum flux left by frequency cancellation. -/
theorem zero_mode_at_third_tilt {A z v μ t vol vac mass : ℝ}
    (lo : 0.68 ≤ A) (hi : A ≤ 0.70) (perm : 1.256e-6 ≤ μ) (cap : μ ≤ 1.257e-6)
    (tilt : t = A ^ 2 / 6) (stress : z ^ 2 * (1 + t) = 25 + 2 * μ * 480652.9902)
    (azimuth : v ^ 2 = t * z ^ 2) (hv : 0 < vol) (thin : vol ≤ 0.01)
    (hm : 0 ≤ mass) (flux : z ^ 2 * mass ≤ vol * vac) :
    0.012 < 2 * (5/3 : ℝ) * μ * 480652.9902 - v ^ 2 ∧ mass ≤ vac - v ^ 2 * mass := by
  obtain ⟨axial, _, merid, _⟩ := HelicalTrialTilt.third_tilt lo hi perm cap tilt stress azimuth
  exact ⟨compression_margin perm merid.le,
    axial_mode_gap hv thin (by linarith : 24 ≤ z ^ 2) merid.le hm flux⟩

/-- The missing constant coefficient and the other Fourier coefficients
can have different strictly positive margins. Their sum controls the trace. -/
theorem modal_gap {u v zero rest total c d : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (normalized : u + v = 1)
    (hzero : c * u ≤ zero) (hrest : d * v ≤ rest) (energy : zero + rest ≤ total) :
    min c d ≤ total := by
  calc
    min c d = min c d * (u + v) := by rw [normalized, mul_one]
    _ = min c d * u + min c d * v := by ring
    _ ≤ c * u + d * v := add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hu)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hv)
    _ ≤ total := (add_le_add hzero hrest).trans energy

/-- Converging inner and outer graph displacements turn a chosen positive
reference width into minimum clearance independent of the number of cells. -/
theorem fixed_standoff {h inner outer gap : ℝ}
    (hi : inner ≤ h / 4) (ho : h - h / 4 ≤ outer) (measured : outer - inner ≤ gap) :
    h / 2 ≤ gap := by linarith

/-- The scale is one electronvolt per initially loaded triton in joules.
At the specified reaction-rate ceiling, fourteen nanoseconds cannot recover it. -/
theorem no_short_break_even {s : Contract.PulseSpec}
    {h : Contract.PulseHistory s.duration} {Q scale : ℝ}
    (hQ : 0 < Q) (target : 1 ≤ Q) (goal : s.goal = .absorbedGain Q hQ)
    (positive : 0 < scale) (paid : scale ≤ (h.startupAbsorbed : ℝ))
    (events : h.fusion.total s.duration ≤ scale * (17589000 * 0.18 * s.duration))
    (short : s.duration ≤ 14e-9) : ¬ Contract.FinitePulsePerformance s h := by
  intro perf
  unfold Contract.FinitePulsePerformance at perf
  rw [goal] at perf
  obtain ⟨_, hs, aux, _, gain⟩ := perf
  have recover := mul_le_mul_of_nonneg_right target (add_nonneg hs aux)
  have yield := mul_le_mul_of_nonneg_left
    (show 17589000 * 0.18 * s.duration ≤ (0.045 : ℝ) by linarith) positive.le
  linarith only [gain, recover, aux, paid, positive, events, yield]

/-- A longer pulse occupies the vacuum whereas a shorter pulse fails the
gain target. Both requirements concern the same launch and duration. -/
theorem no_break_even_with_empty_annulus {s : Contract.PulseSpec}
    {h : Contract.PulseHistory s.duration} {Q scale : ℝ} {emptyAnnulus : Prop}
    (hQ : 0 < Q) (target : 1 ≤ Q) (goal : s.goal = .absorbedGain Q hQ)
    (positive : 0 < scale) (paid : scale ≤ (h.startupAbsorbed : ℝ))
    (events : h.fusion.total s.duration ≤ scale * (17589000 * 0.18 * s.duration))
    (tail : 14e-9 ≤ s.duration → ¬ emptyAnnulus) :
    ¬ (emptyAnnulus ∧ Contract.FinitePulsePerformance s h) := by
  rintro ⟨vac, perf⟩
  rcases le_total s.duration 14e-9 with short | long
  · exact no_short_break_even hQ target goal positive paid events short perf
  · exact tail long vac

end PlasmaLean.Design.UniformTiltedCollar
