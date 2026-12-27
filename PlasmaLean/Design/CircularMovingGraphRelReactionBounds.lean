/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionOutcome

/-! # Uniform amplitude and mass bounds on each local event outcome -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

variable {p : ℝ≥0∞} {out : Outcome} (P : Parameters)

/-- Common rate bound on the incident pair kernel. -/
def Parameters.K := ‖P.q‖ * 16.9

/-- Upper bound for the mass of either incoming fuel. -/
def Parameters.mass := cap.real univ * P.A

/-- Each hazard is bounded by the same constant. -/
def Parameters.loss := P.K * P.mass

/-- A pointwise bound for the event count, independent of the test population. -/
def Parameters.rate := P.K * (P.mass * P.mass)

/-- The constants vanish naturally if the multiplier or fuel ceiling vanishes. -/
theorem Parameters.nonneg : 0 ≤ P.K ∧ 0 ≤ P.mass ∧ 0 ≤ P.loss ∧ 0 ≤ P.rate := by
  have k : 0 ≤ P.K := mul_nonneg (norm_nonneg _) (by norm_num)
  have m : 0 ≤ P.mass := mul_nonneg measureReal_nonneg P.hA
  exact ⟨k,m,mul_nonneg k m,mul_nonneg k (mul_nonneg m m)⟩

/-- The clipping uses no fuel when the selected species is absent. -/
theorem feed_zero (i : Fin 6) : feed P (0 : Fiber p) i =ᵐ[cap] 0 := by
  have b : Mild.Box P.A (0 : Fiber p) := by
    filter_upwards [Lp.coeFn_zero ℝ p Flight.Species.μ] with z e
    rw [e]
    exact ⟨le_rfl,P.hA⟩
  rw [feed_fixed P b le_rfl]
  exact ae_restrict_of_ae (species_ae (Lp.coeFn_zero ℝ p Flight.Species.μ) i)

/-- Nonnegative populations on the incoming cap. -/
theorem feed_population (u : Fiber p) (i : Fin 6) : Population cap (feed P u i) := by
  have h := feed_weight P u i
  exact ⟨h.meas,h.nonneg,h.finite⟩

/-- Each of the four outcomes vanishes in vacuum. -/
theorem Outlet.zero (o : Outlet out) : density P out (0 : Fiber p) =ᵐ[volume] 0 := by
  have w := (o.regular P (0 : Fiber p)).2.2
  apply (integral_eq_zero_iff_of_nonneg_ae w.nonneg w.finite).mp
  rw [o.integral P,count]
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (feed_zero P (p := p) 0)] with z e
  simp [pairDensity,e]

/-- Uniform L¹ bound directly from the two incident counts. -/
theorem Outlet.mass (o : Outlet out) (u : Fiber p) :
    normOne volume (density P out u) ≤ P.rate := by
  obtain ⟨_,_,w⟩ := o.regular P u
  have h := scaledRate_bound P.hc P.q
  have i := feed_weight P u 0
  have j := feed_weight P u 1
  have r : normOne volume (density P out u) = ∫ x, density P out u x :=
    integral_congr_ae (w.nonneg.mono fun _ hx => Real.norm_of_nonneg hx)
  rw [r,o.integral P]
  refine (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
    ((h.norm i.finite j.finite).trans ?_))
  exact mul_le_mul_of_nonneg_left (mul_le_mul (feed_mass P u 0) (feed_mass P u 1)
    (integral_nonneg fun _ => norm_nonneg _) P.nonneg.2.1) P.nonneg.1

/-- Pointwise output bound uniform in all fiber inputs and both exponents.
Its only phase ceiling is the one fixed for the two fuels. -/
theorem Outlet.box (o : Outlet out) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {r : ℝ≥0∞} (u : Fiber r),
      ∀ᵐ x, density P out u x ∈ Icc (0:ℝ) N := by
  obtain ⟨C,p,b⟩ := o.compression
  have t := mul_nonneg P.nonneg.1 (mul_nonneg P.hA P.hA)
  refine ⟨P.K * (P.A*P.A)*C,mul_nonneg t p.le,?_⟩
  intro r u
  have d : ∀ᵐ z ∂cap.prod cap, pairDensity (scaledRate P.c P.q)
      (feed P u 0) (feed P u 1) z ≤ P.K * (P.A*P.A) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (feed_box P u 0),
      Measure.quasiMeasurePreserving_snd.ae (feed_box P u 1)] with z i j
    exact mul_le_mul ((le_abs_self _).trans ((scaledRate_bound P.hc P.q).bound z))
      (mul_le_mul i.2 j.2 j.1 P.hA) (mul_nonneg i.1 j.1) P.nonneg.1
  have e : ∀ᵐ y ∂draws.restrict (active P.c),
      ENNReal.ofReal (pairDensity (scaledRate P.c P.q)
        (feed P u 0) (feed P u 1) y.1) ≤ ENNReal.ofReal (P.K * (P.A*P.A)) :=
    ae_restrict_of_ae ((event_ae d).mono fun _ h => ENNReal.ofReal_le_ofReal h)
  apply birth_bound (mul_nonneg t p.le)
  rw [law,gain_active,Emitter.cloud]
  refine le_trans (Measure.map_mono (withDensity_mono e) o.cont.measurable) ?_
  rw [withDensity_const,Measure.map_smul _ o.cont.measurable.aemeasurable,
    ENNReal.ofReal_mul t,← smul_smul]
  exact _root_.smul_le_smul_left _ (b _)

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
