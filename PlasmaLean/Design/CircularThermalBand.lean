/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularInverseBand
public import PlasmaLean.Theory.Circular.ThermalWeight

/-! # Energy and pitch windows with Maxwellian birth weights -/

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

include D in
/-- Eligibility can be fixed independently of the allowed radial excursion,
time horizon, field scale and temperature. -/
theorem regular_support (hh : IsHarmonic p) (hp : Seed.Fits p)
    {m μ : ℝ} (hm : 0 < m) (hu : 0 < μ) {E I : Set ℝ}
    (he : E ∈ 𝓝 (μ*(2-cos θ))) (hi : I ∈ 𝓝 ((2-cos θ)⁻¹)) :
    ∃ R : ℝ, 0 < R ∧ ∀ S ⊆ Metric.closedBall (mirrorCenter θ μ) R,
      trappedReference (target p) m S E I = S ∧
        ∀ b ∈ S, b.1 ∈ domain ∧ target p b.1 ≠ 0 := by
  have h := D.reference_near hh hp hm hu (S := univ) univ_mem he hi
  have v := (D.state_valid hh hp π).self_of_nhds
  rw [D.center_state] at v
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  have valid : ∀ᶠ b in 𝓝 (mirrorCenter θ μ), b.1 ∈ domain ∧ target p b.1 ≠ 0 :=
    (continuous_fst.tendsto (mirrorCenter θ μ)).eventually ((eventually_mem_set.mpr (vac.isOpen.mem_nhds v.1)).and ((vac.contDiffOn.contDiffAt
        (vac.isOpen.mem_nhds v.1)).continuousAt.eventually_ne v.2))
  obtain ⟨R,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem h valid)
  refine ⟨R,rp,fun S incl => ⟨?_,fun b hb => (sub (incl hb)).2⟩⟩
  exact Set.Subset.antisymm (fun _ hb => hb.1)
    (fun _ hb => ⟨hb,(sub (incl hb)).1.2⟩)

/-- A prescribed reference population may extend beyond the local chart.
Only measurability and finite mass of the full trapped reference are needed. -/
theorem weighted_band (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    {m μ r T : ℝ} (hm : 0 < m) (hu : 0 < μ) (hr : 0 < r)
    {S : Set GCBirth} {E I : Set ℝ}
    (hs : S ∈ 𝓝 (mirrorCenter θ μ)) (he : E ∈ 𝓝 (μ*(2-cos θ)))
    (hi : I ∈ 𝓝 ((2-cos θ)⁻¹))
    (meas : MeasurableSet (trappedReference (target p) m S E I))
    (fin : thermalMeasure (target p) m T (trappedReference (target p) m S E I) ≠ ⊤) :
    InverseBand p θ μ m r (thermalMeasure (target p) m T) S E I := by
  have v := (D.state_valid hh hp π).self_of_nhds
  rw [D.center_state] at v
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  exact D.inverse_band hh hp h hm hu hr hs he hi meas fin
    (fun _ hρ => thermalMeasure_ball m T hρ
      (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds v.1)).continuousAt v.2)

/-- An unconditional family of finite reference populations, including every
sufficiently small closed birth ball and every positive temperature. -/
theorem compact_bands (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    {m μ : ℝ} (hm : 0 < m) (hu : 0 < μ) {E I : Set ℝ}
    (he : E ∈ 𝓝 (μ*(2-cos θ))) (hi : I ∈ 𝓝 ((2-cos θ)⁻¹)) :
    ∃ R : ℝ, 0 < R ∧ ∀ S ∈ 𝓝 (mirrorCenter θ μ), IsCompact S →
      S ⊆ Metric.closedBall (mirrorCenter θ μ) R →
      trappedReference (target p) m S E I = S ∧
      ∀ T r : ℝ, 0 < T → 0 < r →
        InverseBand p θ μ m r (thermalMeasure (target p) m T) S E I := by
  obtain ⟨R,rp,good⟩ := D.regular_support hh hp hm hu he hi
  refine ⟨R,rp,?_⟩
  intro S hs compact incl
  obtain ⟨eq,valid⟩ := good S incl
  refine ⟨eq,fun T r _ hr => D.weighted_band hh hp h hm hu hr hs he hi ?_ ?_⟩
  · rw [eq]
    exact compact.measurableSet
  rw [eq]
  have vac : VacuumField domain (target p) := PolynomialField.toroidal_vacuum 2 p hh
  exact thermalMeasure_finite m T compact fun b hb =>
    (vac.contDiffOn.contDiffAt (vac.isOpen.mem_nhds (valid b hb).1)).continuousAt

end PlasmaLean.Circular.Construction.Flow.PhaseData
