/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBandContract

/-! # Coverage of the entire eligible thermal reference population -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Kinetic.GCLittlejohn Contract Fields

open Filter MeasureTheory
open scoped Topology

theorem full_band {p : Poly} {θ m μ q T r t : ℝ} {S : Set GCBirth} {E I : Set ℝ}
    (hm : 0 < m) (hr : 0 < r) (hq : q ≠ 0) (hh : IsHarmonic p)
    (hs : S ∈ 𝓝 (mirrorCenter θ μ)) (ht : 0 < t)
    (meas : MeasurableSet (trappedReference (target p) m S E I))
    (fin : thermalMeasure (target p) m T (trappedReference (target p) m S E I) ≠ ⊤)
    (pos : 0 < thermalMeasure (target p) m T (trappedReference (target p) m S E I))
    (ev : ∀ᶠ L : ℝ in atTop, ∀ b ∈ trappedReference (target p) m S E I,
      TubeOrbit p m (L*q) r t b) :
    ∀ᶠ L : ℝ in atTop, BandContract (bandSpec p L m q T r t S E I 1) (L • target p) := by
  let R := trappedReference (target p) m S E I
  let ν := thermalMeasure (target p) m T
  have cov : BirthCoverage ν R R 1 :=
    BirthCoverage.full meas fin (ENNReal.toReal_pos pos.ne' fin)
  filter_upwards [ev,eventually_gt_atTop (0:ℝ)] with L h hL
  have base : GuidingCentreBand (target p) m (L*q) mirrorAxis ν S R E I 1 r t := by
    refine ⟨hm,mul_ne_zero hL.ne' hq,mirrorAxis_nonempty,mirrorAxis_compact,ht,hr.le,cov,?_,?_⟩
    · intro b hb
      obtain ⟨γ,o,_⟩ := h b hb
      exact ⟨γ,o⟩
    · intro b hb u hu z hz
      exact (h b hb).radial hh hu hz
  have scaled : ScaledBand p L m q T r t S R E I 1 := by
    have a := base.rescale hL
    unfold ν at a
    rw [thermalMeasure_rescale hL] at a
    refine ⟨a,?_⟩
    rintro _ ⟨b,hb,rfl⟩ u hu z hz
    have other := (amplitude_orbit (target p) hL m q b.2.2 b.1 b.2.1 z u).mp hz
    exact ((h b hb).all_regular hh hu other).1
  exact scaled.contract hh hL hs zero_lt_one le_rfl

end PlasmaLean.Circular.Construction.Flow.PhaseData
