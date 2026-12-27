/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitScalar

/-! # Strong limits for the actual six-species collision rates -/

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

variable {p : ℝ≥0∞} {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {P : Parameters} {R M : ℝ}
    {U : ℕ → X → Fiber p} {u : X → Fiber p}
    {D T : ℕ → X → Space → ℝ} {d f : X → Space → ℝ}

/-- Jointly measurable fuel representatives on the ball used in the
velocity averaging estimate, linked a.e. to the actual momentum fibers. -/
structure FuelPhase (σ : Measure X) (R M : ℝ) (P : Parameters)
    (u : X → Fiber p) (d f : X → Space → ℝ) : Prop where
  first : Phase σ (Average.ν R) M d
  second : Phase σ (Average.ν R) M f
  physical : ∀ᵐ x ∂σ, IncidentData P (u x) (d x) (f x)

/-- Moment convergence of the physical fuels. The mass bound is common
across the approximations. No convergence of the phase functions in norm
or control over other species is required. -/
def FuelLimit (σ : Measure X) (R : ℝ) (P : Parameters)
    (U : ℕ → X → Fiber p) (u : X → Fiber p) : Prop :=
  62000 ≤ R ∧ ∃ (M : ℝ) (D T : ℕ → X → Space → ℝ) (d f : X → Space → ℝ),
    0 ≤ M ∧ (∀ n, FuelPhase σ R M P (U n) (D n) (T n)) ∧ FuelPhase σ R M P u d f ∧
    StrongMoments σ (Average.ν R) D d ∧ StrongMoments σ (Average.ν R) T f

/-- Direct construction from the two strong-moment conclusions of
velocity averaging and pointwise agreement on the incident window. -/
theorem FuelLimit.of_moments (r : 62000 ≤ R) (m : 0 ≤ M)
    (a : ∀ n, Phase σ (Average.ν R) M (D n)) (b : ∀ n, Phase σ (Average.ν R) M (T n))
    (i : Phase σ (Average.ν R) M d) (j : Phase σ (Average.ν R) M f)
    (w : ∀ n, ∀ᵐ x ∂σ, IncidentData P (U n x) (D n x) (T n x))
    (v : ∀ᵐ x ∂σ, IncidentData P (u x) (d x) (f x))
    (l : StrongMoments σ (Average.ν R) D d) (k : StrongMoments σ (Average.ν R) T f) :
    FuelLimit σ R P U u :=
  ⟨r,M,D,T,d,f,m,fun n => ⟨a n,b n,w n⟩,⟨i,j,v⟩,l,k⟩

variable [IsFiniteMeasure σ]

/-- Every continuous pair observable passes to the limit on the physical
reaction fibers. Compactness is provided by the accepted kernel itself. -/
theorem FuelLimit.continuous_score (h : FuelLimit σ R P U u)
    {W : Space × Space → ℝ} (c : Continuous W) :
    StrongScalar σ (fun n x => score P W (U n x)) (fun x => score P W (u x)) := by
  obtain ⟨r,M,D,T,d,f,m,a,b,l,k⟩ := h
  let F := scaledRate P.c P.q * W
  let ν := Average.ν R
  have z : PairTest F := scaledRate_test P.c P.q c
  obtain ⟨C,g⟩ := z.bounded
  have y : StrongScalar σ (fun n => localCount ν ν F (D n) (T n))
      (localCount ν ν F d f) := by
    have s := (norm_nonneg _).trans (g.bound 0)
    exact ⟨fun n => (a n).first.count_integrable (a n).second z,
      b.first.count_integrable b.second z,
      ⟨C*(M*M),by positivity,fun n => (a n).first.count_bound (a n).second g,
        b.first.count_bound b.second g⟩,
      l.pair k (fun n => (a n).first) (fun n => (a n).second) b.first b.second m z⟩
  exact y.congr (fun n => (a n).physical.mono fun _ v => (v.score_eq r W).symm)
    (b.physical.mono fun _ v => (v.score_eq r W).symm)

/-- Reaction count, total incoming pressure loss, helium kinetic power
and helium pressure birth rate converge together on the same sequence. -/
theorem FuelLimit.controller (h : FuelLimit σ R P U u) :
    StrongScalar σ (fun n x => events P (U n x)) (fun x => events P (u x)) ∧
    StrongScalar σ (fun n x => lossU P (U n x)) (fun x => lossU P (u x)) ∧
    StrongScalar σ (fun n x => birthK P (U n x)) (fun x => birthK P (u x)) ∧
    StrongScalar σ (fun n x => birthU P (U n x)) (fun x => birthU P (u x)) := by
  obtain ⟨a,k,b⟩ := tests_continuous
  refine ⟨?_,h.continuous_score a,h.continuous_score k,h.continuous_score b⟩
  simpa only [score_one] using h.continuous_score (W := 1) continuous_const

/-- The two fuel losses and both product births can be tested by any
continuous laboratory momentum observable, without bounding it at infinity. -/
theorem FuelLimit.outlet (h : FuelLimit σ R P U u)
    {out : Outcome} (o : Outlet out) {φ : Space → ℝ} (c : Continuous φ) :
    StrongScalar σ (fun n x => ∫ y, density P out (U n x) y * φ y)
      (fun x => ∫ y, density P out (u x) y * φ y) := by
  have e := h.continuous_score (observe_continuous o.cont c)
  exact e.congr (fun n => ae_of_all _ fun x => (o.score_eq P (U n x) c).2)
    (ae_of_all _ fun x => (o.score_eq P (u x) c).2)

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
