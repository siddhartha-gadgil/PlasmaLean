/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularReference
public import PlasmaLean.Design.CircularRadialBand
public import PlasmaLean.Theory.Circular.LocalCoverage

/-! # Trapped-birth bands for a prescribed finite reference population -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Kinetic.GCLittlejohn Kinetic.VacuumLittlejohnLocal Contract Fields
open scoped RealInnerProductSpace
local notation "State" => Euclid3 × ℝ
variable {p : Poly}

variable {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

/-- A fixed covered ball and its exact share of the reference measure.
The same ball, fraction and time coefficient work at every admitted scale. -/
def InverseBand (p : Poly) (θ μ m r : ℝ) (ν : Measure GCBirth)
    (S : Set GCBirth) (E I : Set ℝ) : Prop :=
  ∃ C η ρ : ℝ, 0 < C ∧ 0 < η ∧ 0 < ρ ∧
    let V := Metric.ball (mirrorCenter θ μ) ρ
    let f := ν.real V / ν.real (trappedReference (target p) m S E I)
    0 < f ∧ ∀ ε : ℝ, ε ≠ 0 → |ε| < η →
      GuidingCentreBand (target p) m ε⁻¹ mirrorAxis ν S V E I f r (C/ε^2) ∧
      ∀ b ∈ V, ∀ t ∈ Icc 0 (C/ε^2), ∀ z, GCBirthOrbitOn (target p) m ε⁻¹ b z t → (z t).1 ∈ domain

/-- No global positivity condition on the measure is required. -/
theorem inverse_band (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    {m μ r : ℝ} (hm : 0 < m) (hu : 0 < μ) (hr : 0 < r)
    {S : Set GCBirth} {E I : Set ℝ}
    (hs : S ∈ 𝓝 (mirrorCenter θ μ)) (he : E ∈ 𝓝 (μ*(2-cos θ)))
    (hi : I ∈ 𝓝 ((2-cos θ)⁻¹)) {ν : Measure GCBirth}
    (meas : MeasurableSet (trappedReference (target p) m S E I))
    (fin : ν (trappedReference (target p) m S E I) ≠ ⊤)
    (pos : ∀ ρ : ℝ, 0 < ρ → 0 < ν (Metric.ball (mirrorCenter θ μ) ρ)) :
    InverseBand p θ μ m r ν S E I := by
  let R := trappedReference (target p) m S E I
  have ref := D.reference_near hh hp hm hu hs he hi
  obtain ⟨C,η,cp,ep,steps⟩ := D.center_control hh hp h hm hu hr
  obtain ⟨ρ,rp,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem ref steps)
  let V := Metric.ball (mirrorCenter θ μ) ρ
  have incl : V ⊆ R := sub.trans inter_subset_left
  have pv : 0 < ν.real V :=
    ENNReal.toReal_pos (pos ρ rp).ne' (measure_ne_top_of_subset incl fin)
  have le := measureReal_mono incl fin
  have pr := pv.trans_le le
  have cov : BirthCoverage ν R V (ν.real V / ν.real R) :=
    ⟨meas,Metric.isOpen_ball.measurableSet,incl,fin,pr,div_pos pv pr,(div_le_one pr).mpr le,
      (div_mul_cancel₀ _ pr.ne').le⟩
  refine ⟨C,η,ρ,cp,ep,rp,div_pos pv pr,?_⟩
  intro ε ne small
  have orbits (b : GCBirth) (hb : b ∈ V) : TubeOrbit p m ε⁻¹ r (C/ε^2) b :=
    (sub hb).2 ε ne small
  refine ⟨?_,fun b hb _ ht _ other => ((orbits b hb).all_regular hh ht other).1⟩
  refine ⟨hm,inv_ne_zero ne,mirrorAxis_nonempty,mirrorAxis_compact,
    div_pos cp (sq_pos_of_ne_zero ne),hr.le,cov,?_,?_⟩
  · intro b hb
    obtain ⟨γ,d,_⟩ := orbits b hb
    exact ⟨γ,d⟩
  exact fun b hb _ ht _ other => (orbits b hb).radial hh ht other

/-- Prescribe the support, energy and pitch windows before choosing
the tube radius or charge. Only the reference mass must be finite. -/
theorem band_open_measure (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    {m μ r : ℝ} (hm : 0 < m) (hu : 0 < μ) (hr : 0 < r)
    {S : Set GCBirth} {E I : Set ℝ}
    (hs : S ∈ 𝓝 (mirrorCenter θ μ)) (he : E ∈ 𝓝 (μ*(2-cos θ)))
    (hi : I ∈ 𝓝 ((2-cos θ)⁻¹)) {ν : Measure GCBirth} [ν.IsOpenPosMeasure]
    (meas : MeasurableSet (trappedReference (target p) m S E I))
    (fin : ν (trappedReference (target p) m S E I) ≠ ⊤) :
    InverseBand p θ μ m r ν S E I :=
  D.inverse_band hh hp h hm hu hr hs he hi meas fin
    (fun _ hρ => Metric.isOpen_ball.measure_pos ν ⟨_,Metric.mem_ball_self hρ⟩)

end PlasmaLean.Circular.Construction.Flow.PhaseData
