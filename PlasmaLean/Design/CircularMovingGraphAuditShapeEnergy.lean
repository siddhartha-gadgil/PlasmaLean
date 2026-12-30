/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditShapeLevels

/-! # The shifted variational form and its restrictions to higher Sobolev orders -/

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

/-- At level r the inputs have order r+1 and the dual load has order r. -/
structure Energy (i o : CurvedFace) (r : ℕ) where
  high : 4 ≤ r
  A : Pair →ₗ[ℝ] Pair →ₗ[ℝ] ℝ
  symm : ∀ x z, A x z = A z x
  cont : ∀ x, Continuous (A x)
  shape : ∀ x : Pair, ShapeDerivative i o (synthesis (r+1) x.1) (synthesis (r+1) x.2)
  form : ∀ x z, A x z = totalEnergy (shape x) (shape z)

namespace Energy

def retag {g k' : Label} (v : ShapeDerivative i o h k)
    (e : h = g) (d : k = k') : ShapeDerivative i o g k' := e ▸ d ▸ v

theorem energy_retag {a b c d u v : Label}
    (x : ShapeDerivative i o h k) (y : ShapeDerivative i o a b)
    (e : h = c) (f : k = d) (g : a = u) (j : b = v) :
    totalEnergy (retag x e f) (retag y g j) = totalEnergy x y := by
  cases e; cases f; cases g; cases j; rfl

variable (u : Energy i o r)

def next : Energy i o (r+1) where
  high := u.high.trans (Nat.le_succ _)
  A := u.A.compl₁₂ down.toLinearMap down.toLinearMap
  symm x z := u.symm (down x) (down z)
  cont x := (u.cont (down x)).comp down.continuous
  shape x := retag (u.shape (down x)) (synthesis_loseOne (r+1) x.1)
    (synthesis_loseOne (r+1) x.2)
  form x z := (u.form (down x) (down z)).trans (energy_retag _ _ _ _ _ _).symm

theorem pos (x : Pair) (ne : x ≠ 0) : 0 < u.A x x := by
  have hs : 4 ≤ r+1 := u.high.trans (Nat.le_succ _)
  rw [u.form]
  refine totalEnergy_pos _ (synthesis_continuous hs _) (synthesis_continuous hs _)
    (synthesis_periodic _) (synthesis_periodic _) (fun e => ne ?_)
  exact Prod.ext (values_faithful hs _ e.1) (values_faithful hs _ e.2)

theorem load (y : Pair) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
    pairing u.high i o 1 x y ^ 2 ≤ C * u.A x x := by
  let b := synthesis r y.1
  let c := synthesis r y.2
  have ni := weightedRow_nonneg i b
  have no := weightedRow_nonneg o c
  refine ⟨2 * (weightedRow i b b + weightedRow o c c),by positivity,?_⟩
  intro x
  have hs : 4 ≤ r+1 := u.high.trans (Nat.le_succ _)
  rw [u.form,pairing_eq,one_mul]
  exact totalEnergy_load _ (synthesis_continuous hs _) (synthesis_continuous hs _)
    (synthesis_continuous u.high _) (synthesis_continuous u.high _)

end Energy

end ShapeAudit
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
