/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetSite

/-! # Every realized pulse at a sufficiently large common length pays the same budgets -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched
namespace Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun Forms Contract Vacuum
open scoped Interval

open Gross.Tree.Kinetic
open Orbit.Magnetic

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : ℝ → Ray.MatrixField}
    {u : Traces v} {J : Gaps u} {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (chargeUnit ε) M 10} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)} {r : Measurement d}
    {K C₁ C E B Z R ρ H ζ l joules frac : ℝ} {X : InterfacePrice}

/-- The length threshold is chosen without any upper bound on angular
coefficients. This implication still requires a realized pulse. -/
theorem Site.account (site : Site v W ρ)
    (g : Radials b y L hi) (pw : ∀ᶠ Λ in atTop, Rapid.Devices b W H w Λ)
    (pH : 0 < H) (pX : FacePrice b y L hi w X) (C₁ C : ℝ)
    (pz : 0 < ζ) (pl : 0 < l) (pj : 0 < joules) (pf : 0 < frac) :
    ∀ᶠ Λ in atTop, ∀ {S} {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
      {r : Measurement d} {K E B Z R}, (∀ i, 0 ≤ α i) →
      Measured r y K C₁ → Onset.UniformElectricLaw d →
      Performance r y (C*(w+14)) E B Z R →
      Fleet r y K C₁ C E B Z R ρ H X ζ l joules frac := by
  unfold FacePrice at pX
  filter_upwards [site.isolated w,site.domain w,pw,pX,
    cap_length H pf,cap_length X.total pf,v.exit_size pf,eventually_ge_atTop (30/(frac*l)),
    survey_scale x l pf pj,survey_scale x l (by norm_num : (0:ℝ) < 0.01) pj,
    measured_output b y L hi C₁ w,Pair.measured_ledger g (C₁*(w+13)) (C*(w+14)) pz]
    with Λ en ob s f z k a i e u l₀ k₀ S α d r K E B Z R p m o n
  obtain ⟨A,D,h⟩ := ob
  have t := r.survey m.preserved pl e.1 e.2
  have t₀ := r.survey m.preserved pl u.1 u.2
  have b₀ := r.marked_bill m.preserved t₀
  have c := reach m s p pH z k h pl pf a i t (fun laws => f p m h laws)
  have env := en m.preserved
  have led := k₀ env m.bulk m.fields n.electromagnetic
  have prod := l₀ m
  refine ⟨m,o,n,prod,led,t₀,c,b₀.1,b₀.2,?_⟩
  intro Δ pd
  exact ⟨stored p env pd,expense r b₀.1 prod led (stored p env pd)⟩

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
