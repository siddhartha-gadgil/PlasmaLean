/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitRate

/-! # Narrow limits of individual momentum fibers -/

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

variable {p : ℝ≥0∞} {P : Parameters} {R : ℝ} {v : ℕ → Fiber p} {u : Fiber p}

/-- Pointwise bounds on the two physical fuel slots throughout the averaging
ball. This permits all four other species to have arbitrary phase amplitudes. -/
def FuelBox (P : Parameters) (R : ℝ) (u : Fiber p) : Prop :=
  ∀ i : Fin 6, i = 0 ∨ i = 1 → ∀ᵐ x ∂Average.ν R, u (i,x) ∈ Icc 0 P.A

/-- A full a.e. phase bound on the two named species is sufficient. -/
theorem fuelBox_of_slots (h : ∀ᵐ y ∂Flight.Species.μ, y.1 = 0 ∨ y.1 = 1 →
    u y ∈ Icc 0 P.A) : FuelBox P R u :=
  fun i e => ae_restrict_of_ae ((species_ae h i).mono fun _ a => a e)

/-- Weak convergence of the two fuel distributions against continuous
functions on a fixed ball, as supplied by the almost-everywhere branch
of the compactness theorem. -/
structure Narrow (P : Parameters) (R : ℝ) (v : ℕ → Fiber p) (u : Fiber p) : Prop where
  radius : 62000 ≤ R
  seq : ∀ n, FuelBox P R (v n)
  limit : FuelBox P R u
  moments : ∀ i : Fin 6, i = 0 ∨ i = 1 → ∀ φ : Space → ℝ, Continuous φ →
    Tendsto (fun n => ∫ x, φ x * v n (i,x) ∂Average.ν R) atTop
      (𝓝 (∫ x, φ x * u (i,x) ∂Average.ν R))

/-- A one-point base measure for the cellwise form of the product theorem. -/
def point : Measure Unit := Measure.dirac ()

/-- This localization has unit mass. -/
instance point_probability : IsProbabilityMeasure point := by
  unfold point
  infer_instance

/-- The phase hypothesis on a single cell follows directly from the fuel
bounds and measurability of each Lp representative. -/
theorem FuelBox.single (h : FuelBox P R u) (i : Fin 6) (a : i = 0 ∨ i = 1) :
    Phase point (Average.ν R) ((Average.ν R).real univ * P.A) (fun _ x => u (i,x)) := by
  have m : Measurable (fun x : Space => u (i,x)) :=
    (Lp.stronglyMeasurable u).measurable.comp (measurable_const.prodMk measurable_id)
  have : IsFiniteMeasure (Average.ν R) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have b := (h i a).mono fun _ x => (Real.norm_of_nonneg x.1).le.trans x.2
  have j := Integrable.of_bound m.aestronglyMeasurable P.A b
  refine ⟨m.comp measurable_snd,ae_of_all _ fun _ => ⟨j,?_⟩⟩
  rw [← smul_eq_mul,← integral_const]
  exact integral_mono_ae j.norm (integrable_const _) b

/-- Narrow convergence on one cell gives precisely the strong moment
hypotheses on a one-point base region. -/
theorem Narrow.single (h : Narrow P R v u) :
    FuelLimit point R P (fun n _ => v n) (fun _ => u) := by
  have m (i : Fin 6) (a : i = 0 ∨ i = 1) :
      StrongMoments point (Average.ν R) (fun n _ x => v n (i,x)) (fun _ x => u (i,x)) := by
    intro φ c _
    simpa only [normOne,point,integral_dirac,Pi.sub_apply,average] using
      tendsto_iff_norm_sub_tendsto_zero.mp (h.moments i a φ c)
  have e {w : Fiber p} (b : FuelBox P R w) :
      IncidentData P w (fun x => w (0,x)) (fun x => w (1,x)) :=
    incident_of_ball h.radius EventuallyEq.rfl EventuallyEq.rfl
      (b 0 (Or.inl rfl)) (b 1 (Or.inr rfl))
  exact FuelLimit.of_moments h.radius (mul_nonneg measureReal_nonneg P.hA)
    (fun n => (h.seq n).single 0 (Or.inl rfl)) (fun n => (h.seq n).single 1 (Or.inr rfl))
    (h.limit.single 0 (Or.inl rfl)) (h.limit.single 1 (Or.inr rfl))
    (fun n => ae_of_all _ fun _ => e (h.seq n)) (ae_of_all _ fun _ => e h.limit)
    (m 0 (Or.inl rfl)) (m 1 (Or.inr rfl))

/-- Recover ordinary convergence from the single-cell localization. -/
theorem StrongScalar.pointwise {a : ℕ → Unit → ℝ} {b : Unit → ℝ} (h : StrongScalar point a b) :
    Tendsto (fun n => a n ()) atTop (𝓝 (b ())) := by
  simpa only [point,integral_dirac] using h.integral

/-- Simultaneous convergence of every event input read by the controller. -/
theorem Narrow.controller (h : Narrow P R v u) :
    Tendsto (fun n => events P (v n)) atTop (𝓝 (events P u)) ∧
    Tendsto (fun n => lossU P (v n)) atTop (𝓝 (lossU P u)) ∧
    Tendsto (fun n => birthK P (v n)) atTop (𝓝 (birthK P u)) ∧
    Tendsto (fun n => birthU P (v n)) atTop (𝓝 (birthU P u)) := by
  obtain ⟨a,b,c,d⟩ := h.single.controller
  exact ⟨a.pointwise,b.pointwise,c.pointwise,d.pointwise⟩

/-- Weak convergence of the exact physical removal or boosted birth
associated to any one continuous laboratory test. -/
theorem Narrow.outlet (h : Narrow P R v u) {out : Outcome}
    (o : Outlet out) {φ : Space → ℝ} (c : Continuous φ) :
    Tendsto (fun n => ∫ y, density P out (v n) y * φ y) atTop
      (𝓝 (∫ y, density P out u y * φ y)) :=
  (h.single.outlet o c).pointwise

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
