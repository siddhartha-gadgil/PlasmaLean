/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressDual

/-! # Keeping the prescribed square-root Fourier weight in the energy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- Exact contribution of a single Fourier mode. The stored coordinates use
the larger equivalent radius 1 + |m| + |n|. -/
def cost (a : Heights) (k : FaceMode) := (halfWeight k / R k 0) * ‖a k‖^2

theorem cost_nonneg (a : Heights) (k : FaceMode) : 0 ≤ cost a k :=
  mul_nonneg (div_nonneg (zero_le_one.trans (halfWeight_one _))
    (zero_le_one.trans (Frequency.one_le _ _))) (sq_nonneg _)

/-- Continuity is needed only on finite sets of modes. -/
theorem cost_cont (k : FaceMode) : Continuous (fun a : Heights => cost a k) :=
  continuous_const.mul ((lp.evalCLM ℝ (fun _ : FaceMode => ℂ) 2 k).continuous.norm.pow 2)

/-- Recover the exact surface norm, with no equivalence loss. -/
theorem cost_sum {a : Heights} {f : Label} (h : Reads i f a) :
    HasSum (cost a) (i.loadHalf f) := by
  rw [WallL2.cost]
  apply h.norm.1.hasSum.congr_fun
  intro k
  have p : 0 < R k 0 := zero_lt_one.trans_le (Frequency.one_le _ _)
  rw [cost,h k,square,← mul_assoc,div_mul_cancel₀ _ p.ne']

variable (r : Normal u s)

include r in
/-- A smooth upper estimate by a continuous quadratic expression passes to
the full domain by monotone exhaustion of the Fourier modes. -/
theorem pass_to_domain {Φ : s.V → ℝ} (c : Continuous Φ)
    (b : ∀ a : Motion i o Ψ, i.loadHalf (first a) + o.loadHalf (last a) ≤ Φ (s.i a))
    (k : Audit.Labels u s) (x : s.V) :
    i.loadHalf (k.f x) + o.loadHalf (k.g x) ≤ Φ x := by
  have h : Reads i (k.f x) (r.h x) := fun j => (fourier u s r k x j).1
  have g : Reads o (k.g x) (r.g x) := fun j => (fourier u s r k x j).2
  refine le_of_tendsto ((cost_sum h).add (cost_sum g)) (Eventually.of_forall fun S => ?_)
  let A (y : s.V) := ∑ j ∈ S, (cost (r.h y) j + cost (r.g y) j)
  have ca : Continuous A := continuous_finsetSum _ (fun j _ =>
    ((cost_cont j).comp r.h.continuous).add ((cost_cont j).comp r.g.continuous))
  refine s.dense.induction_on (p := fun y => A y ≤ Φ y) x (isClosed_le ca c) ?_
  intro a
  obtain ⟨t,w⟩ := reads u s r a
  have p := (cost_sum t).add (cost_sum w)
  exact (p.summable.sum_le_tsum S
    (fun j _ => add_nonneg (cost_nonneg _ _) (cost_nonneg _ _))).trans (p.tsum_eq.trans_le (b a))

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
