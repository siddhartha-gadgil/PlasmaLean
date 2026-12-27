/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitCellOf

/-! # The controlled limit on canonical zero-extended phase densities -/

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

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {σ : Measure X} {P : Parameters} {s : Sensors}
    {R C : ℝ} {D : Fin 6 → ℕ → X → Space → ℝ} {g : Fin 6 → X → Space → ℝ}

/-- Local momentum state formed from six species by the same zero extension. -/
def cellsOf (R : ℝ) (g : Fin 6 → X → Space → ℝ) (x : X) :=
  cellOf R (fun i => g i x)

/-- Canonical sequence for passing the reaction law to a limit. -/
def familyOf (R : ℝ) (D : Fin 6 → ℕ → X → Space → ℝ) (n : ℕ) :=
  cellsOf R (fun i => D i n)

/-- Kinetic inputs on the observation region. Only the approximants
must supply sharp phase and fuel bounds. -/
structure Observations (σ : Measure X) (P : Parameters) (s : Sensors) (R C : ℝ)
    (D : Fin 6 → ℕ → X → Space → ℝ) (g : Fin 6 → X → Space → ℝ) : Prop where
  joint : ∀ i n, Measurable (Function.uncurry (D i n))
  meas : ∀ i, Measurable (Function.uncurry (g i))
  box : ∀ i n, ∀ᵐ z ∂σ.prod (Average.ν R), D i n z.1 z.2 ∈ Icc 0 s.v.M
  fuel : ∀ i ∈ fuels, ∀ n, ∀ᵐ z ∂σ.prod (Average.ν R), D i n z.1 z.2 ∈ Icc 0 P.A
  coarse : ∀ i, ∀ᵐ z ∂σ.prod (Average.ν R), ‖g i z.1 z.2‖ ≤ C
  moments : ∀ i, ∀ᵐ x ∂σ, ∀ φ : Space → ℝ, Continuous φ →
    Tendsto (fun n => average (Average.ν R) φ (D i n) x) atTop
      (𝓝 (average (Average.ν R) φ (g i) x))

namespace Observations

variable (o : Observations σ P s R C D g)

include o

/-- Both ceilings hold simultaneously in each approximant. -/
theorem seq (n : ℕ) : ∀ᵐ x ∂σ, OnBall P s R (fun i => D i n x) := by
  have f (i : Fin 6) : ∀ᵐ x ∂σ, i ∈ fuels →
      ∀ᵐ p ∂Average.ν R, D i n x p ∈ Icc 0 P.A := by
    by_cases a : i ∈ fuels
    · exact (Measure.ae_ae_of_ae_prod (o.fuel i a n)).mono fun _ h _ => h
    exact ae_of_all _ fun _ h => (a h).elim
  filter_upwards [ae_all_iff.mpr (fun i => Measure.ae_ae_of_ae_prod (o.box i n)),
    ae_all_iff.mpr f] with x b k
  exact ⟨fun i => (o.joint i n).of_uncurry_left,b,k⟩

/-- The same two ceilings hold in the limit on this one subsequence.
In particular the smaller fuel ceiling can be kept before applying the
collision operator. -/
theorem limit : ∀ᵐ x ∂σ, OnBall P s R (fun i => g i x) := by
  have : IsFiniteMeasure (Average.ν R) := ⟨by
    simpa only [Average.ν,Measure.restrict_apply_univ] using
      (isCompact_closedBall (0:Space) R).measure_lt_top (μ := volume)⟩
  filter_upwards [ae_all_iff.mpr o.seq,ae_all_iff.mpr o.moments,
    ae_all_iff.mpr (fun i => Measure.ae_ae_of_ae_prod (o.coarse i))] with x h l z
  have k (i : Fin 6) {M : ℝ} (a : ∀ n, ∀ᵐ p ∂Average.ν R, D i n x p ∈ Icc 0 M) :
      ∀ᵐ p ∂Average.ν R, g i x p ∈ Icc 0 M :=
    retain_ceiling (fun n => (o.joint i n).of_uncurry_left)
      (o.meas i).of_uncurry_left a (z i) (l i)
  exact ⟨fun i => (o.meas i).of_uncurry_left,fun i => k i (fun n => (h n).box i),
    fun i a => k i (fun n => (h n).fuel i a)⟩

/-- All inputs to the controlled source are supplied by the phase
observations. No extension, density, or clipping assumptions outside
the observation ball are required. -/
theorem regional (c : Continuous s.w.χ) (d : Continuous s.v.χ) :
    RegionalLimit σ P s R (familyOf R D) (cellsOf R g) :=
  RegionalLimit.of_phases c d o.joint o.meas
    (fun n => (o.seq n).mono fun _ h => h.stopped) (o.limit.mono fun _ h => h.stopped)
    (fun i n => (o.seq n).mono fun _ h => h.slot i)
    (fun i => o.limit.mono fun _ h => h.slot i) o.moments

end Observations

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
