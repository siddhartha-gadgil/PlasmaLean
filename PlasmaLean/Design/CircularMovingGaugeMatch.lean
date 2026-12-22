/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGaugePair

/-! # Pressure comparison from endpoint data on a common tube -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData



namespace GaugePair
variable {q : Plan} {x y D A B J Q : ℝ} (g : GaugePair q x y D A B J Q)

theorem input {C r R freq left right : ℝ} (w : Allowed q freq)
    (pq : 0 < Q) (lo : r ≤ 1/Q) (hi : 1/Q ≤ R) (close : |y-freq| ≤ D)
    (he : 81*A*D^2 ≤ q.e) (hv : 81*B*D^2+6*D ≤ q.e)
    (cost : q.run.budget.tailFactor*q.e^2 +
      Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * D^2 ≤ C*D^2)
    (tube : g.setup.Tube freq) (first : g.setup.SliceAt freq 1 left)
    (last : g.setup.SliceAt freq (1+(x-y)/D) right) :
    PairInput D C r R freq x y left right := by
  have e := g.bounds close
  exact ⟨q,g.setup,w,81*A,81*B,81*J,6,Q,0,g.radius.ge,pq,lo,hi,
    e.initial he hv,tube.prepared w,fun _ _ => rfl,e.firstBounds w,cost,first,last⟩

end GaugePair

def GaugeData (D C r R freq x y left right : ℝ) :=
  ∃ (q : Plan) (A B J Q : ℝ) (g : GaugePair q x y D A B J Q) (w : Allowed q freq),
    0 < Q ∧ r ≤ 1/Q ∧ 1/Q ≤ R ∧ 81*A*D^2 ≤ q.e ∧ 81*B*D^2+6*D ≤ q.e ∧
    q.run.budget.tailFactor*q.e^2 +
      Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * D^2 ≤ C*D^2 ∧
    g.setup.Tube freq ∧ g.setup.SliceAt freq 1 left ∧ g.setup.SliceAt freq (1+(x-y)/D) right

theorem gauge_match {η γ δ a b D C r R m M : ℝ} {P : ℝ × ℝ → ℝ}
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pg : 0 < γ) (bound : 8192 * threeRatio D C r R (1/2) 2 m M * γ ≤ min η 1)
    (pd : 0 < δ) (zero : P (a,b) = 0)
    (p : 0 < D) (small : C*D < r) (width : 2*δ+|a-b| ≤ D) (hm : 0 < m) (hM : 0 < M)
    (row : ∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → GaugeData D C r R f x y (P (y,f)) (P (x,f)))
    (col : ∀ x ∈ threeWindow γ δ a, ∃ (H V : Ham) (U : Domain H V m M),
      ∀ y ∈ threeWindow γ δ b, U.HasPeriod y (P (x,y))) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b P x y) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b P x y) := by
  apply moving_match hp ha hb pg bound pd zero p small (by linarith [abs_nonneg (a-b)]) hm hM _ col
  intro f hf x hx y hy lt
  obtain ⟨q,A,B,J,Q,g,w,pq,lo,hi,he,hv,cost,tube,first,last⟩ := row f hf x hx y hy lt
  have h : |y-f| ≤ D := by
    have yf : |y-a| ≤ δ := hy.2
    have fb : |f-b| ≤ δ := hf.2
    rw [abs_le] at yf fb ⊢
    constructor <;> linarith [le_abs_self (a-b),neg_le_abs (a-b)]
  exact g.input w pq lo hi h he hv cost tube first last

end PlasmaLean.Circular.CoilControl.Newton
