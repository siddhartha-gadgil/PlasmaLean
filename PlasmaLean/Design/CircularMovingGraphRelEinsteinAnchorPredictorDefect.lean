/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorReal

/-! # A defect certificate from uncorrected-strip tests and a real chart identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

namespace Predictor

variable {s b γ σ L A B T r h E J : ℝ} {d e : Data} {Q : Newton.Angular}
variable {t m M β : ℝ} {R S : MetricSheet t m M β} {i j : Newton.Angular}
variable {w D : ℝ} {q : Plan}

/-- At the Newton scale D either the absolute error, or the actual secant,
may be more expensive. -/
def normalized (w r h E J Δ D : ℝ) :=
  max (h*r/D^2) (errorPrice w r h E J/(Δ*D))

theorem normal_bounds {Δ : ℝ} (p : 0 < Δ) (pd : 0 < D) :
    h*r ≤ normalized w r h E J Δ D * D^2 ∧
    errorPrice w r h E J ≤ Δ * (normalized w r h E J Δ D * D) := by
  refine ⟨(div_le_iff₀ (sq_pos_of_pos pd)).mp (le_max_left _ _),?_⟩
  rw [mul_left_comm Δ]
  exact (div_le_iff₀ (mul_pos p pd)).mp (le_max_right _ _)

theorem Joint.defect (a : Joint d e b Q i j w L r h E J)
    (rad : q.ρ = 4) (width : q.s ≤ w/2) (sm : r < w/8)
    (c : d.Regular b w Q) (k : e.Regular b w Q)
    (left : ZeroRegular R q.s) (right : ZeroRegular S q.s)
    (eq : Transfer d R b Q) (eq' : Transfer e S b Q)
    (lt : d.predicted b Q < e.predicted b Q) (pd : 0 < D) :
    let Δ := e.predicted b Q - d.predicted b Q
    let C := normalized w r h E J Δ D
    Defect R S q (e.predicted b Q) (d.predicted b Q) D C (2*C)
      (twistPrice w L r h E J / Δ) (mean (curvature R)).re := by
  intro Δ C
  have ps : 0 < q.s := by linarith [q.run.init,q.run.pos 0,q.run.room 0]
  have v := eq.on_strip left ps width sm c a.left
  have v' := eq'.on_strip right ps width sm k a.right
  have u := left.average ps
  have p : 0 < Δ := sub_pos.mpr lt
  have bnd := normal_bounds (h:=h) (r:=r) (w:=w) (E:=E) (J:=J) p pd
  refine ⟨rad,lt,pd,fun z hz => (left z hz).deriv.2.1,
    fun z hz => (right z hz).deriv.2.1,u.1,u.2,?_,?_,?_⟩
  · intro z hz
    obtain ⟨y,t⟩ := a.energy _ (smaller width hz)
    rw [(v z hz).1,(v' z hz).1]
    exact ⟨y.trans bnd.1,t.trans bnd.2⟩
  · intro z hz
    obtain ⟨y,t⟩ := a.speed _ (smaller width hz)
    rw [(v z hz).2.1,(v' z hz).2.1]
    constructor
    · rw [mul_assoc 2 h] at y
      rw [mul_assoc 2 C]
      exact y.trans (mul_le_mul_of_nonneg_left bnd.1 (by norm_num))
    rw [mul_assoc 2 C,mul_left_comm _ (2:ℝ)]
    exact t.trans (mul_le_mul_of_nonneg_left bnd.2 (by norm_num))
  intro z hz
  rw [(v z hz).2.2,(v' z hz).2.2,mul_div_cancel₀ _ p.ne']
  exact (a.twist _ (smaller width hz)).2

end Predictor

end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
