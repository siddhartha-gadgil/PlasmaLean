/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionCoulomb

/-! # Conduction equals the opposite displacement on almost every meridional half-plane -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {d h t u : ℝ}

/-- A single physical band of parallel meridional half-planes. -/
def band (h d : ℝ) := Ioo (-(d*h)) (d*h)

theorem test_profile (pd : 0 < d) {g : ℝ → ℝ} (c : ContDiff ℝ ∞ g)
    (b : tsupport g ⊆ band h d) :
    ∃ f, Profile h f ∧ weighted d f = g := by
  refine ⟨fun s => d * g (d*s),⟨?_,?_⟩,?_⟩
  · have a : ContDiff ℝ 2 g := c.of_le (by simp)
    exact contDiff_const.mul (a.comp (contDiff_const.mul contDiff_id))
  · intro s hs
    have e : g (d*s) = 0 := by
      by_contra a
      have l : |d*s| < d*h := abs_lt.mpr (b (subset_tsupport g a))
      rw [abs_mul,abs_of_pos pd] at l
      exact l.not_ge (mul_le_mul_of_nonneg_left hs pd.le)
    rw [e,mul_zero]
  ext s
  rw [weighted,mul_inv_cancel_left₀ pd.ne',inv_mul_cancel_left₀ pd.ne']

theorem by_profiles (pd : 0 < d) {F G H : ℝ → ℝ}
    (i : Integrable F) (j : Integrable G) (k : Integrable H)
    (e : ∀ f, Profile h f →
      (∫ s, weighted d f s * F s) =
        (∫ s, weighted d f s * G s) - (∫ s, weighted d f s * H s)) :
    ∀ᵐ s ∂volume.restrict (band h d), F s = G s - H s := by
  have m : ∀ᵐ s ∂volume, s ∈ band h d → (F - (G - H)) s = 0 := by
    refine (show IsOpen (band h d) from isOpen_Ioo).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((i.sub (j.sub k)).integrableOn.locallyIntegrableOn) ?_
    intro g c cp b
    obtain ⟨f,p,eq⟩ := test_profile pd c b
    have z := e f p
    rw [eq] at z
    obtain ⟨B,bb⟩ := cp.exists_bound_of_continuous c.continuous
    have int {a : ℝ → ℝ} (l : Integrable a) : Integrable (fun s => g s * a s) :=
      l.bdd_mul c.continuous.measurable.aestronglyMeasurable (ae_of_all _ bb)
    simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
    have sub : Integrable (fun s => g s * G s - g s * H s) := (int j).sub (int k)
    rw [integral_sub (int i) sub,integral_sub (int j) (int k),z,sub_self]
  apply (ae_restrict_iff' (show MeasurableSet (band h d) from measurableSet_Ioo)).mpr
  filter_upwards [m] with s hs h
  exact sub_eq_zero.mp (hs h)

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

theorem sections_fubini (he : 0 < ε) (pl : 0 < Λ)
    (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) (le : t ≤ u)
    {f : ℝ → ℝ} (p : Profile h f) :
    (∫ s, weighted (SI.light*Λ) f s * ∫ a in Ioc t u, amperes r a s) =
      ∫ a in t..u, currentSI r (cut f) a := by
  let g := weighted (SI.light*Λ) f
  obtain ⟨B,_,b⟩ := p.bound
  have m : Measurable (fun z : ℝ × ℝ => g z.2) :=
    (weighted_cont _ p.regular.continuous).measurable.comp measurable_snd
  have i : Integrable (Function.uncurry (fun a s => g s * amperes r a s))
      ((volume.restrict (Ioc t u)).prod volume) :=
    (amperes_space_time r he pl ht hu).bdd_mul m.aestronglyMeasurable
      (ae_of_all _ fun z => weighted_bound (mul_pos light_pos pl) b z.2)
  have w := integral_integral_swap i
  simp only [integral_const_mul] at w
  rw [intervalIntegral.integral_of_le le,← w]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  exact (current_sections r he pl p
    (show a ∈ Icc 0 10 from ⟨ht.1.trans ha.1.le,ha.2.trans hu.2⟩)).symm

/-- For every fixed pair of times in the pulse, the true SI kinetic
current is integrable in time on almost every parallel meridional cut in
the band. Its time integral is precisely minus the increment of electric
displacement flux through that same cut. The null set may depend on the
endpoints. No trace on a prescribed plane is used. -/
theorem section_balance (w : WallData v H μ p₁ p₂ β i o U V D W Ψ C₁)
    (he : 0 < ε) (ready : Ready v W h Λ)
    (ht : t ∈ Icc 0 10) (hu : u ∈ Icc 0 10) (le : t ≤ u) :
    ∀ᵐ s ∂volume.restrict (band h (SI.light*Λ)),
      IntervalIntegrable (fun a => amperes r a s) volume t u ∧
      (∫ a in t..u, amperes r a s) = coulombs r t s - coulombs r u s := by
  have i := amperes_space_time r he ready.1 ht hu
  have e : ∀ᵐ s ∂volume.restrict (band h (SI.light*Λ)),
      (∫ a in Ioc t u, amperes r a s) = coulombs r t s - coulombs r u s := by
    refine by_profiles (mul_pos light_pos ready.1) i.integral_prod_right
      (coulombs_int r w ready.1 ht) (coulombs_int r w ready.1 hu) ?_
    intro f p
    rw [sections_fubini r he ready.1 ht hu le p,meridian_balance r w he ready p ht hu,
      flux_sections r w ready.1 p ht,flux_sections r w ready.1 p hu]
  filter_upwards [e,ae_restrict_of_ae i.prod_left_ae] with s hs h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le,intervalIntegral.integral_of_le le]
  exact ⟨h,hs⟩


end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
