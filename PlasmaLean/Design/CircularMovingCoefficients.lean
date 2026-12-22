/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAnchor

/-! # Metric coefficient estimates for a moving pair -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval NNReal

open Metric




open JetData








namespace MetricSheet
variable {t m M β : ℝ} (S : MetricSheet t m M β)



structure Comparison (T : MetricSheet t m M β) (q : Plan) (x y D A B J Q : ℝ) : Prop where
  radius : q.ρ = 4
  lt : y < x
  pd : 0 < D
  unit : D ≤ 1
  drop : |t| ≤ D^2
  left : ∀ v ∈ strip q.s, S.StraightAt y v
  right : ∀ v ∈ strip q.s, T.StraightAt x v
  continuous : Continuous (fun p : ℝ × ℝ => S.twistCoef (p.1,p.2))
  average : mean S.twistCoef = (Q:ℂ)
  energy : ∀ v ∈ strip q.s, ‖S.energyCoef v‖ ≤ A ∧
    ‖T.energyCoef v-S.energyCoef v‖ ≤ (x-y)*A
  speed : ∀ v ∈ strip q.s, ‖S.velocityCoef v‖ ≤ B ∧
    ‖T.velocityCoef v-S.velocityCoef v‖ ≤ (x-y)*B
  twist : ∀ v ∈ strip q.s, ‖T.twistCoef v-S.twistCoef v‖ ≤ (x-y)*J

namespace Comparison
variable {S T : MetricSheet t m M β} {q : Plan} {x y D A B J Q : ℝ}
  (d : S.Comparison T q x y D A B J Q)

include d in
theorem scale {u v : ℂ} {C : ℝ} (e : ‖u‖ ≤ C) (f : ‖v-u‖ ≤ (x-y)*C) :
    ‖(t:ℂ)*u‖ ≤ C*D^2 ∧ ‖(t:ℂ)*v-(t:ℂ)*u‖ ≤ (x-y)*(C*D) := by
  rw [← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have dt : |t| ≤ D := d.drop.trans (by nlinarith [d.pd,d.unit])
  exact ⟨(mul_le_mul d.drop e (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_comm _ _),
    (mul_le_mul dt f (norm_nonneg _) d.pd.le).trans_eq (by ring)⟩

def pair (d : S.Comparison T q x y D A B J Q) : GaugePair q x y D A B J Q where
  Hy := S.H
  Hx := T.H
  H₀ := S.anchorH (y-D)
  Vy := S.V
  Vx := T.V
  V₀ := S.anchorV (y-D)
  Q₀ := S.twistCoef
  continuous := d.continuous
  average := d.average
  radius := d.radius
  lt := d.lt
  pd := d.pd
  h₀ v hv := (S.anchor_jet (d.left v hv) _).1
  v₀ v hv := by simpa using (S.anchor_jet (d.left v hv) (y-D)).2.1
  q₀ v hv := (S.anchor_jet (d.left v hv) _).2.2.1
  dy v hv := (S.coefficients (d.left v hv)).2.2.1
  dx v hv := (T.coefficients (d.right v hv)).2.2.1
  d₀ v hv := (S.anchor_jet (d.left v hv) _).2.2.2
  hy v hv := by
    rw [(S.coefficients (d.left v hv)).1]
    exact (d.scale (d.energy v hv).1 (d.energy v hv).2).1
  hd v hv := by
    rw [(S.coefficients (d.left v hv)).1,(T.coefficients (d.right v hv)).1]
    exact (d.scale (d.energy v hv).1 (d.energy v hv).2).2
  vy v hv := by
    rw [(S.coefficients (d.left v hv)).2.1]
    exact (d.scale (d.speed v hv).1 (d.speed v hv).2).1
  vd v hv := by
    rw [(S.coefficients (d.left v hv)).2.1,(T.coefficients (d.right v hv)).2.1]
    exact (d.scale (d.speed v hv).1 (d.speed v hv).2).2
  qy v hv := by
    rw [(S.coefficients (d.left v hv)).2.2.2,sub_self,norm_zero]
    have pj := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (d.twist v hv)) (sub_pos.mpr d.lt)
    exact mul_nonneg pj d.pd.le
  qd v hv := by
    rw [(S.coefficients (d.left v hv)).2.2.2,(T.coefficients (d.right v hv)).2.2.2]
    exact d.twist v hv

end Comparison
end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
