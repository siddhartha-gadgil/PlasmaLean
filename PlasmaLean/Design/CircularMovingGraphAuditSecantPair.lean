/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditSecantScale

/-! # Joint estimate for the two real graphs of a pressure pencil -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric
open scoped Interval

namespace SecantAudit

open JetData

theorem pair {d : Settings} {σ U V D : ℝ} {run : Schedule d.s σ (7*D) U V d.r}
    {A B J Q C t m M β x y f r R : ℝ} {w : Allowed (d.plan run) f}
    {S T : MetricSheet t m M β} (a : S.Comparison T (d.plan run) x y D A B J Q)
    (pu : 0 < U) (pa : 0 ≤ A) (pc : 0 ≤ C) (pm : 0 < m) (pM : 0 < M)
    (cost : MovingCosts w D C m A B J Q)
    (pq : 0 < Q) (lo : r ≤ 1/Q) (hi : 1/Q ≤ R)
    (tube : a.pair.setup.Tube f) (ms : S.g.ShiftMargin t d.r S.r S.F)
    (mt : T.g.ShiftMargin t d.r T.r T.F)
    (width : x-y ≤ D) (close : |y-f| ≤ D) (near : |x-f| ≤ D) :
    S.QuadraticPair T D C r R f x y ∧
    Accurate S.relative f D (C+2*((C+R)*(C/U))) ∧
    Accurate T.relative f D (C+2*((C+R)*(C/U))) := by
  have pos := div_pos (sub_pos.mpr a.lt) a.pd
  have left : a.pair.setup.Compatible 1 S.relative.U :=
    S.compatible rfl (by funext z v; simp [GaugePair.setup,flatSetup,pencilField,
      MetricSheet.Comparison.pair,pencil_one,MetricSheet.H])
      (by funext z v; simp [GaugePair.setup,flatSetup,pencilField,
        MetricSheet.Comparison.pair,pencil_one,MetricSheet.V]) ms
  have right : a.pair.setup.Compatible (1+(x-y)/D) T.relative.U :=
    T.compatible rfl (by funext z v; simp only [GaugePair.setup,flatSetup,pencilField,
      MetricSheet.Comparison.pair,Complex.ofReal_add,Complex.ofReal_one,pencil_next pos,MetricSheet.H])
      (by funext z v; simp only [GaugePair.setup,flatSetup,pencilField,
        MetricSheet.Comparison.pair,Complex.ofReal_add,Complex.ofReal_one,pencil_next pos,MetricSheet.V]) mt

  refine ⟨cost.quadratic a pq lo hi tube ms mt,?_,?_⟩
  · exact endpoint a.pair w pm pM pq hi close cost.1 cost.2.1 cost.2.2.1
      cost.2.2.2.1 tube pc a.unit (scale cost pu a.pd pa) (by rw [a.radius]; norm_num [mem_ball])
      S.relative left (by ring) close
  · have dp := a.pd
    have le := (div_le_one dp).mpr width
    exact endpoint a.pair w pm pM pq hi close cost.1 cost.2.1 cost.2.2.1
      cost.2.2.2.1 tube pc a.unit (scale cost pu a.pd pa) (by
        rw [a.radius,mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt]
        constructor <;> linarith) T.relative right (by field_simp; ring) near

end SecantAudit
end PlasmaLean.Circular.CoilControl.Newton
