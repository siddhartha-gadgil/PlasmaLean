/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCoefficients

/-! # Zero absolute period from comparisons of actual metric branches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData








namespace MetricSheet
variable {t m M β : ℝ} (S : MetricSheet t m M β)




def PreparedPair (T : MetricSheet t m M β) (D C r R freq x y : ℝ) :=
  ∃ (q : Plan) (A B J Q : ℝ) (d : S.Comparison T q x y D A B J Q) (w : Allowed q freq),
    0 < Q ∧ r ≤ 1/Q ∧ 1/Q ≤ R ∧ 81*A*D^2 ≤ q.e ∧ 81*B*D^2+6*D ≤ q.e ∧
    q.run.budget.tailFactor*q.e^2 +
      Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * D^2 ≤ C*D^2 ∧
    d.pair.setup.Tube freq ∧ S.g.ShiftMargin t q.r S.r S.F ∧ T.g.ShiftMargin t q.r T.r T.F

theorem PreparedPair.surface {T S : MetricSheet t m M β} {D C r R freq x y : ℝ}
    (p : S.PreparedPair T D C r R freq x y) :
    SurfacePair D C r R freq x y S.relative T.relative := by
  obtain ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,tube,ms,mt⟩ := p
  have pos := div_pos (sub_pos.mpr d.lt) d.pd
  refine ⟨q,A,B,J,Q,d.pair,w,pq,lo,hi,he,hv,cost,tube,
    S.compatible rfl ?_ ?_ ms,T.compatible rfl ?_ ?_ mt⟩
  all_goals
    funext z v
    simp only [GaugePair.setup,flatSetup,pencilField,Comparison.pair,Complex.ofReal_add,
      Complex.ofReal_one,pencil_one,pencil_next pos,H,V]

end MetricSheet

theorem metric_match {t η γ δ a b D C r R m M β : ℝ} (S : ℝ → MetricSheet t m M β)
    (hp : 0 < η) (ha : a ∈ retained η 3) (hb : b ∈ retained η 3)
    (pg : 0 < γ) (bound : 8192 * threeRatio D C r R (1/2) 2 m M * γ ≤ min η 1)
    (pd : 0 < δ) (central : (S a).U.HasPeriod b 0)
    (p : 0 < D) (small : C*D < r) (width : 2*δ+|a-b| ≤ D) (hm : 0 < m) (hM : 0 < M)
    (data : ∀ f ∈ threeWindow γ δ b, ∀ x ∈ threeWindow γ δ a, ∀ y ∈ threeWindow γ δ a,
      y < x → (S y).PreparedPair (S x) D C r R f x y) :
    let B := fun z : ℝ × ℝ => (S z.1).relative.period z.2 - -β
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      (∃ x ∈ Ioo a (a+h), ∃ y ∈ Ioo b (b+h), ThreeMatched γ δ a b B x y ∧ (S x).absolute.AnalyticPeriod y 0) ∧
      (∃ x ∈ Ioo (a-h) a, ∃ y ∈ Ioo (b-h) b, ThreeMatched γ δ a b B x y ∧ (S x).absolute.AnalyticPeriod y 0) := by
  intro B
  have sol := (surface_match (fun x => (S x).relative) hp ha hb pg bound pd
    ((S a).central central) p small width hm hM
    (fun f hf x hx y hy lt => (data f hf x hx y hy lt).surface)).2
  filter_upwards [sol] with h good
  obtain ⟨⟨x,hx,y,hy,e,g⟩,⟨u,hu,v,hv,d,k⟩⟩ := good
  exact ⟨⟨x,hx,y,hy,e,(S x).restore g⟩,u,hu,v,hv,d,(S u).restore k⟩

end PlasmaLean.Circular.CoilControl.Newton
