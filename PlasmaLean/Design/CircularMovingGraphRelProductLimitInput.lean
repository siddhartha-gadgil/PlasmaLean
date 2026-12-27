/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphVelocityAverageMoments
public import PlasmaLean.Design.CircularMovingGraphRelReactionShell
public import PlasmaLean.Design.CircularMovingGraphRelLocalLimitSquare

/-! # Local strong-product limits on the stopped momentum ball -/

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

variable {p : ℝ≥0∞} {P : Parameters} {R : ℝ} {u : Fiber p}
    {d f : Space → ℝ}

/-- Identify the two physical fuel representatives on the accepted window.
The condition concerns neither products nor the other charged species. -/
structure IncidentData (P : Parameters) (u : Fiber p) (d f : Space → ℝ) : Prop where
  fuels : Fuels P u
  deuterium : (fun x => u (0,x)) =ᵐ[cap] d
  tritium : (fun x => u (1,x)) =ᵐ[cap] f

/-- The exact slot representatives give incident data whenever clipping
does not affect the two incoming populations. -/
theorem Fuels.data (h : Fuels P u) :
    IncidentData P u (fun x => u (0,x)) (fun x => u (1,x)) :=
  ⟨h,EventuallyEq.rfl,EventuallyEq.rfl⟩

/-- It suffices to identify physical representatives bounded by the fuel
ceiling on the larger fixed momentum ball used for velocity averaging. -/
theorem incident_of_ball (r : 62000 ≤ R)
    (i : (fun x => u (0,x)) =ᵐ[Average.ν R] d)
    (j : (fun x => u (1,x)) =ᵐ[Average.ν R] f)
    (a : ∀ᵐ x ∂Average.ν R, d x ∈ Icc 0 P.A)
    (b : ∀ᵐ x ∂Average.ν R, f x ∈ Icc 0 P.A) :
    IncidentData P u d f := by
  have m : ae cap ≤ ae (Average.ν R) :=
    ae_mono (Measure.restrict_mono_set _ (closedBall_subset_closedBall r))
  refine ⟨?_,i.filter_mono m,j.filter_mono m⟩
  intro k e
  rcases e with rfl | rfl
  · filter_upwards [i.filter_mono m,a.filter_mono m] with x h g
    exact h.symm ▸ g
  · filter_upwards [j.filter_mono m,b.filter_mono m] with x h g
    exact h.symm ▸ g

/-- A full pair integral is unchanged by restricting both coordinates to
any ball containing the intrinsic incident window. -/
theorem pair_on_ball (P : Parameters) (d f : Space → ℝ) (r : 62000 ≤ R)
    (W : Space × Space → ℝ) :
    count (Average.ν R) (Average.ν R) (scaledRate P.c P.q * W) d f =
      count volume volume (scaledRate P.c P.q * W) d f := by
  rw [count,count,Average.ν,Measure.prod_restrict]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z h
  have a : scaledRate P.c P.q z = 0 := by
    by_contra e
    have j := scaled_support P z e
    exact h ⟨closedBall_subset_closedBall r j.1,closedBall_subset_closedBall r j.2⟩
  rw [pairDensity,Pi.mul_apply,a,zero_mul,zero_mul]

/-- The actual scalar rate on the six-species fiber is the pair integral
of the two velocity-averaging representatives, with no clipping. -/
theorem IncidentData.score_eq (h : IncidentData P u d f) (r : 62000 ≤ R)
    (W : Space × Space → ℝ) :
    score P W u = count (Average.ν R) (Average.ν R) (scaledRate P.c P.q * W) d f := by
  rw [pair_on_ball P d f r,← pair_on_ball P d f (le_refl 62000) W]
  have i := (h.fuels.fixed 0 (Or.inl rfl)).trans h.deuterium
  have j := (h.fuels.fixed 1 (Or.inr rfl)).trans h.tritium
  unfold score count
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae i,
    Measure.quasiMeasurePreserving_snd.ae j] with z a b
  rw [pairDensity,pairDensity,a,b]

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
