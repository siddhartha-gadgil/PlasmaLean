/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Kinetic.ApproximateInvariant

/-!
# Vacuum collars from a cylindrical angular-momentum cutoff

The signed mechanical momentum variable is the azimuthal component divided by the
particle charge. The sum of its product with radius and the enclosed magnetic flux
is the canonical angular momentum per charge. The lower flux bound follows in the
cylinder from an axial field at least half the specified guide. A finite drift bound
also permits application to individual perturbed trajectories.
-/

public section
namespace PlasmaLean.Kinetic

/-- Outside the guard radius every occupied momentum would need a large value of the
canonical angular momentum. The signed component is bounded below for either charge. -/
theorem angular_momentum_at_guard {B U guard r ψ u : ℝ} (hB : 0 ≤ B)
    (hg : 0 ≤ guard) (hr : guard ≤ r) (hslope : 2 * U ≤ B * guard)
    (hψ : B * r ^ 2 / 4 ≤ ψ) (hu : -U ≤ u) :
    B * guard ^ 2 / 4 - guard * U ≤ ψ + r * u := by
  have hdiff := mul_nonneg hB (sub_nonneg.mpr hr)
  have hp : 0 ≤ B * (r + guard) / 4 - U := by nlinarith only [hdiff, hslope]
  nlinarith only [hψ, mul_le_mul_of_nonneg_left hu (hg.trans hr),
    mul_nonneg (sub_nonneg.mpr hr) hp]

/-- If the angular factor of a cylindrical distribution has this upper cutoff,
a whole outer collar is empty even when both charge signs occur in the hot core. -/
theorem cutoff_vanishes_on_collar {B U guard r ψ u cutoff : ℝ} (G : ℝ → ℝ)
    (hcut : ∀ z, cutoff < z → G z = 0) (hgap : cutoff < B * guard ^ 2 / 4 - guard * U)
    (hB : 0 ≤ B) (hg : 0 ≤ guard) (hr : guard ≤ r) (hslope : 2 * U ≤ B * guard)
    (hψ : B * r ^ 2 / 4 ≤ ψ) (hu : -U ≤ u) :
    G (ψ + r * u) = 0 :=
  hcut _ (hgap.trans_le (angular_momentum_at_guard hB hg hr hslope hψ hu))

/-- If a perturbed orbit starts below the cutoff, even the largest allowed positive
drift through the specified duration cannot carry it to the guard radius. Flux and
mechanical-momentum inequalities are needed only at putative points in the collar. -/
theorem stays_inside_guard {P P' r ψ u : ℝ → ℝ} {B U guard cutoff defect T : ℝ}
    (hB : 0 ≤ B) (hg : 0 ≤ guard) (hslope : 2 * U ≤ B * guard)
    (hdef : 0 ≤ defect) (hP : ∀ s ∈ Set.Icc 0 T, HasDerivAt P (P' s) s)
    (hderiv : ∀ s ∈ Set.Icc 0 T, |P' s| ≤ defect) (hstart : P 0 ≤ cutoff)
    (hgap : cutoff + defect * T < B * guard ^ 2 / 4 - guard * U)
    (hcollar : ∀ t ∈ Set.Icc 0 T, guard ≤ r t →
      B * (r t) ^ 2 / 4 ≤ ψ t ∧ -U ≤ u t ∧ P t = ψ t + r t * u t) :
    ∀ t ∈ Set.Icc 0 T, r t < guard := by
  intro t ht
  by_contra! hr
  obtain ⟨hψ, hu, hp⟩ := hcollar t ht hr
  have hlow := angular_momentum_at_guard hB hg hr hslope hψ hu
  have htime := mul_le_mul_of_nonneg_left ht.2 hdef
  have hupper := excludes_loss hP hderiv ht hstart
    (show defect * t < B * guard ^ 2 / 4 - guard * U - cutoff by linarith)
  rw [hp] at hupper
  exact hupper.not_ge hlow

end PlasmaLean.Kinetic
