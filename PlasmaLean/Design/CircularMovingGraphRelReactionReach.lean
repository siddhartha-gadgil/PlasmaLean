/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionCharge

/-! # Uniform momentum reach for all activated reaction fibers -/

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

variable {p : ℝ≥0∞} (P : Parameters) {out : Outcome}

/-- Information true for every active draw holds almost everywhere on
the support of the corresponding reaction density. -/
theorem Outlet.support (o : Outlet out) (u : Fiber p) {C : Set Space}
    (c : MeasurableSet C) (r : ∀ y ∈ active P.c, out y.1 y.2 ∈ C) :
    ∀ᵐ x, x ∉ C → density P out u x = 0 := by
  obtain ⟨i,a,w⟩ := o.regular P u
  let φ := Cᶜ.indicator (fun _ => (1:ℝ))
  have m : Measurable φ := measurable_const.indicator c.compl
  have b := event P u
  have z : (∫ x in Cᶜ, density P out u x) = 0 := by
    have e := birth_test a φ
    have s : (∫ x, φ x ∂law P out u) = 0 := by
      rw [law,gain_active,Emitter.cloud_test o.cont.measurable b.meas b.nonneg m]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (active_measurable P.c)] with y h
      have d : Function.uncurry out y ∈ C := r y h
      simp only [φ,indicator_of_notMem (notMem_compl_iff.mpr d),zero_mul,Pi.zero_apply]
    rw [s] at e
    simpa only [density,φ,← indicator_mul_right,mul_one,integral_indicator c.compl] using e
  exact (ae_restrict_iff' c.compl).mp
    ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae w.nonneg) w.finite.restrict).mp z)

/-- Compact incident and direction windows give a uniform radius for
each outlet, independent of the fiber and the scaling parameters. -/
theorem Outlet.radius (o : Outlet out) :
    ∃ R : ℝ, ∀ c, ∀ y ∈ active c, out y.1 y.2 ∈ closedBall (0:Space) R := by
  have s : IsCompact (incomingBox ×ˢ (univ : Set Direction)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨R,e⟩ := s.exists_bound_of_continuousOn o.cont.continuousOn
  refine ⟨R,fun _ y h => mem_closedBall_zero_iff.mpr ?_⟩
  exact e y ⟨mem_closedBall_zero_iff.mpr (accepted_cap h).le,mem_univ _⟩

/-- All four contributions vanish above a fixed common momentum, including
when the incoming distributions have unbounded momentum support. -/
theorem net_reach : ∃ R : ℝ, ∀ r ≥ R, ∀ u : Fiber p,
    ∀ᵐ z ∂Flight.Species.μ, z.2 ∉ closedBall (0:Space) r → net P u z = 0 := by
  obtain ⟨D,d⟩ := outlet_D.radius
  obtain ⟨T,t⟩ := outlet_T.radius
  obtain ⟨A,a⟩ := outlet_alpha.radius
  obtain ⟨N,n⟩ := outlet_neutron.radius
  refine ⟨max (max D T) (max A N),?_⟩
  intro r h u
  obtain ⟨i,j⟩ := max_le_iff.mp h
  obtain ⟨x,y⟩ := max_le_iff.mp i
  obtain ⟨v,w⟩ := max_le_iff.mp j
  apply all_species_ae
  intro k
  filter_upwards [outlet_D.support P u measurableSet_closedBall (d P.c),
    outlet_T.support P u measurableSet_closedBall (t P.c),
    outlet_alpha.support P u measurableSet_closedBall (a P.c),
    outlet_neutron.support P u measurableSet_closedBall (n P.c)] with z f g l m
  intro e
  simp [net,place,f (fun b => e (closedBall_subset_closedBall x b)),
    g (fun b => e (closedBall_subset_closedBall y b)),
    l (fun b => e (closedBall_subset_closedBall v b)),
    m (fun b => e (closedBall_subset_closedBall w b))]

/-- The loss shift preserves a spatially local momentum cutoff whenever
it contains the fixed collision range. -/
theorem shifted_reach [Fact (1 ≤ p)] (hp : p = 1 ∨ p = 2) (θ : Activation p) (ρ : ℝ) :
    ∃ R : ℝ, ∀ t, ∀ r ≥ R, ∀ u : Fiber p,
      (∀ᵐ z ∂Flight.Species.μ, z.2 ∉ closedBall (0:Space) r → u z = 0) →
      ∀ᵐ z ∂Flight.Species.μ, z.2 ∉ closedBall (0:Space) r → shifted P hp θ ρ t u z = 0 := by
  obtain ⟨R,e⟩ := net_reach P (p := p)
  refine ⟨R,?_⟩
  intro t r h u v
  filter_upwards [v,e r h u,shifted_ae P hp θ ρ t u] with z a b f
  intro n
  rw [f,a n,b n,mul_zero,mul_zero,add_zero]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
