/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSeparation

/-! # Metric comparisons with a quantitative angle margin -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric

open JetData

namespace MetricSheet
variable {t m M β : ℝ} (S : MetricSheet t m M β)

def StrongPair (T : MetricSheet t m M β) (D C r R freq x y : ℝ) :=
  ∃ (q : Plan) (A B J Q : ℝ) (d : S.Comparison T q x y D A B J Q) (w : Allowed q freq),
    0 < Q ∧ r ≤ 1/Q ∧ 1/Q ≤ R ∧ 81*A*D^2 ≤ q.e ∧ 81*B*D^2+6*D ≤ q.e ∧
    q.run.budget.tailFactor*q.e^2 +
      Setup.firstCost (w.atStep 0) (81*A) (81*B) (81*J) 6 Q * D^2 ≤ C*D^2 ∧
    2*((w.atStep 0).slope (81*A+81*A) * D^2 + 2*q.run.budget.tailFactor*q.e^2) ≤ |β| ∧
    81*B*D^2 < m*(|β|/3) ∧
    d.pair.setup.Tube freq ∧ S.g.ShiftMargin t q.r S.r S.F ∧ T.g.ShiftMargin t q.r T.r T.F

variable {T : MetricSheet t m M β} {D C r R freq x y : ℝ}

theorem StrongPair.prepared {S : MetricSheet t m M β} (p : S.StrongPair T D C r R freq x y) :
    S.PreparedPair T D C r R freq x y := by
  obtain ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,_,_,rest⟩ := p
  exact ⟨q,A,B,J,Q,d,w,pq,lo,hi,he,hv,cost,rest⟩

theorem StrongPair.direction {S : MetricSheet t m M β} (p : S.StrongPair T D C r R freq x y)
    (pm : 0 < m) (pM : 0 < M) (close : |y-freq| ≤ D)
    (per : S.relative.period freq = -β) : Setup.Separated S.relative freq y β := by
  obtain ⟨q,A,B,J,Q,d,w,_,_,_,he,hv,_,margin,gap,tube,ms,_⟩ := p
  have e := d.pair.bounds close
  have mem : ((1:ℝ):ℂ) ∈ ball (0:ℂ) q.ρ := by rw [d.radius]; norm_num [mem_ball]
  refine e.separated pm pM mem ?_ (by simp) rfl (e.initial he hv)
    (tube.prepared w) per margin gap
  exact S.compatible rfl (by funext z v; simp [GaugePair.setup,flatSetup,pencilField,Comparison.pair,H])
    (by funext z v; simp [GaugePair.setup,flatSetup,pencilField,Comparison.pair,V]) ms

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
