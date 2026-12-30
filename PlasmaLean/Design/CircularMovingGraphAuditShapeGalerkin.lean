/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeEnergy

/-! # One derivative of elliptic regularity at every Sobolev level -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped Interval
namespace ShapeAudit

open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PhaseData Stress Metric Persist RotationSeries
open Frequency CoilControl.SmoothBoundary CurvedFace ShapeDerivative TraceProduct
open scoped RealInnerProductSpace ContDiff

variable {i o : CurvedFace} {h k : Label} {K : Set Space} [CompactSpace ↥K]
  {n : ℕ} {μ : ℝ}

variable {r : ℕ}
open Frequency

theorem down_one (r : ℕ) (x : Pair) : synthesis r (down x).1 = synthesis (r+1) x.1 :=
  synthesis_loseOne r x.1

theorem down_two (r : ℕ) (x : Pair) : synthesis r (down x).2 = synthesis (r+1) x.2 :=
  synthesis_loseOne r x.2

namespace Energy

variable (u : Energy i o r) (e : Region i o)

include e

/-- Every higher Sobolev level has its own Galerkin derivative estimate.
The constants depend on this level and the two reference faces. -/
theorem estimates :
    DerivativeBounds u.A (pairing u.high i o 1) down (pairTrials (r+1)) := by
  have hr := u.high
  have hs : 4 ≤ r+1 := by omega
  obtain ⟨D,hx,hy⟩ := angular_bounds i o e.oi e.oo e.axis e.ci e.co e.nest hs
    u.shape (r+1+4+1)
  obtain ⟨C,pc,bd⟩ := entry_decay i o e.oi e.oo e.axis e.ci e.co e.nest hs
    u.shape (r+1+4) hx hy
  refine DerivativeBounds.of_surface_pair (s := r+1) (by omega) i o e.oi e.oo e.axis
    e.ci e.co e.nest u.shape one_pos (fun x z => by rw [one_mul,u.form]) u.symm pc ?_ ?_
  · intro n j k
    rw [trialMatrix,u.form,pairBuild_single,pairBuild_single]
    simp only [tag,fold_zero]
    exact bd j.1 k.1 j.2.val k.2.val
  intro y
  obtain ⟨w,hw⟩ := area_load hr i (smooth_multiplier hr i.area_smooth i.area_periodic) 1 y.1
  obtain ⟨v,hv⟩ := area_load hr o (smooth_multiplier hr o.area_smooth o.area_periodic) 1 y.2
  refine ⟨fun b => if b then synthesis r v else synthesis r w, ‖w‖^2 + ‖v‖^2,
    by positivity,?_,?_,?_⟩
  · rintro (_|_) <;> exact synthesis_continuous hr _
  · intro x
    rw [pairing_eq,mul_add,hw,hv]
    rfl
  · intro n
    exact add_le_add (loadMass_synthesis hr _ w) (loadMass_synthesis hr _ v)

/-- Solvability of the shifted weak equation, gaining one full derivative. -/
theorem solve (y : Pair) :
    ∃ z : Pair, ∀ x, u.A x z = pairing u.high i o 1 x y := by
  let B := pairing u.high i o 1
  have mass (x z) : B x (down z) = B z (down x) := by
    simp only [B,pairing_eq,down_one,down_two]
    rw [weightedRow_comm i (synthesis (r+1) x.1),weightedRow_comm o (synthesis (r+1) x.2)]
  have b := (u.estimates e).trial u.symm u.pos u.cont (pairing_right u.high i o 1)
    (pairing_perfect u.high i o one_pos).1 down_compact mass u.load y
  exact galerkin_solution u.A u.pos u.symm u.cont (B.flip y) (pairing_left u.high i o 1 y) _
    (pairTrials_finite _) (pairTrials_mono _) (pairTrials_dense _) b

end Energy

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
