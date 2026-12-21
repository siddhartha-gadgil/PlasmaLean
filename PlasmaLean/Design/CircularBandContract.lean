/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledBand
public import PlasmaLean.Design.CircularBandAxis
public import PlasmaLean.Theory.Contract.BandSpec

/-! # The fixed-input band predicate for scaled circular fields -/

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

/-- The energy window and the physical velocity distribution stay fixed
as the field changes. Pitch and moment use the new field strength. -/
def bandSpec (p : Poly) (L m q T r t : ℝ) (S : Set GCBirth) (E I : Set ℝ) (f : ℝ) :
    BandSpec where
  m := m
  q := q
  ν := thermalMeasure (L • target p) m T
  support := rescaleBirth L '' S
  energy := E
  pitch := (fun x => x/L) '' I
  axis := bandAxis
  horizon := t
  excursion := r
  minFraction := f

variable {m μ q T r t L f : ℝ} {S V : Set GCBirth} {E I : Set ℝ}

/-- All partial trajectories stay inside the open vacuum region. -/
theorem ScaledBand.contract (h : ScaledBand p L m q T r t S V E I f)
    (hh : IsHarmonic p) (hl : 0 < L) (hs : S ∈ 𝓝 (mirrorCenter θ μ))
    {a : ℝ} (ha : 0 < a) (le : a ≤ f) :
    BandContract (bandSpec p L m q T r t S E I a) (L • target p) := by
  have vac := amplitude_vacuum hh L
  have b := h.1
  have inside : (interior (rescaleBirth L '' S)).Nonempty := by
    let e := rescaleBirthHomeomorph hl
    have near : e '' S ∈ 𝓝 (e (mirrorCenter θ μ)) := by
      rw [← e.map_nhds_eq]
      exact Filter.image_mem_map hs
    exact ⟨_,mem_interior_iff_mem_nhds.mpr near⟩
  refine ⟨⟨b.mass_pos,b.charge_ne,b.horizon_pos,b.excursion_nonneg,ha,
    le.trans b.coverage.fraction_le_one,withDensity_absolutelyContinuous _ _,inside,
    bandAxis_smooth,bandAxis_periodic⟩,?_⟩
  refine ⟨domain,rescaleBirth L '' V,f,vac.isOpen,vac.contDiffOn,vac.div_eq_zero,le,?_,h.2⟩
  simp only [bandSpec,bandAxis_range]
  exact b

/-- The coverage threshold is independent of field amplitude and the
requested time. The amplitude may depend on the requested time. -/
def LongBand (p : Poly) (m q T r : ℝ) (S : Set GCBirth) (E I : Set ℝ) : Prop :=
  ∃ f : ℝ, 0 < f ∧ f ≤ 1 ∧ ∀ t : ℝ, 0 < t → ∀ᶠ L : ℝ in atTop,
    ∀ a : ℝ, 0 < a → a ≤ f → BandContract (bandSpec p L m q T r t S E I a) (L • target p)

theorem InverseBand.long (h : InverseBand p θ μ m r (thermalMeasure (target p) m T) S E I)
    (hh : IsHarmonic p) (hq : q ≠ 0) (hs : S ∈ 𝓝 (mirrorCenter θ μ)) :
    LongBand p m q T r S E I := by
  obtain ⟨ρ,f,_,fp,all⟩ := h.duration hq
  obtain ⟨_,sample⟩ := (all 1 zero_lt_one).exists
  refine ⟨f,fp,sample.1.coverage.fraction_le_one,?_⟩
  intro t ht
  filter_upwards [all t ht,eventually_gt_atTop (0:ℝ)] with L b hl a ha le
  exact b.contract hh hl hs ha le

/-- A prespecified larger reference is allowed provided its trapped
portion is measurable and has finite Maxwellian weight. -/
theorem prescribed_band (hh : IsHarmonic p) (hp : Seed.Fits p) (h : D.TimeHorizon)
    (hm : 0 < m) (hq : q ≠ 0) (hu : 0 < μ) (hr : 0 < r)
    (hs : S ∈ 𝓝 (mirrorCenter θ μ)) (he : E ∈ 𝓝 (μ*(2-cos θ)))
    (hi : I ∈ 𝓝 ((2-cos θ)⁻¹))
    (meas : MeasurableSet (trappedReference (target p) m S E I))
    (fin : thermalMeasure (target p) m T (trappedReference (target p) m S E I) ≠ ⊤) :
    LongBand p m q T r S E I :=
  (D.weighted_band hh hp h hm hu hr hs he hi meas fin).long hh hq hs

end PlasmaLean.Circular.Construction.Flow.PhaseData
