/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorFiber

/-! # Secants of the three residuals before the angular change of coordinates -/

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

theorem squared_gap {x y : ℂ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) (d : ‖x-y‖ ≤ E) :
    ‖(1+x)^2-(1+y)^2‖ ≤ 2*(1+r)*E := by
  have h : ‖(1+x)-(1+y)‖ ≤ E := by simpa using d
  rw [sq,sq]
  exact (prod_sub (bump a) h h (bump b)).trans_eq (by ring)

namespace Loss

variable (loss : Loss b γ σ) (u : d.OnStrip b s A) (v : e.OnStrip b s B)
    (twist : StripFunction s L Q) (qr : RealTrace Q) (room : 2*σ < s)

include loss u v twist qr room

/-- After removing the two predicted constants, both the energy defect
and the speed defect have a small secant. The transformed twist is Lipschitz. -/
theorem error_gaps (near : d.Near e b s T)
    (k : d.Fiber b (s-σ-σ) r h Q) (l : e.Fiber b (s-σ-σ) r h Q)
    (jump : d.Varies e (s-σ-σ) r E J)
    (pr : size γ σ L A ≤ r) (ps : size γ σ L B ≤ r) (pe : size γ σ L T ≤ E)
    {z : Newton.Angles} (hz : z ∈ Newton.strip (s-σ-σ)) :
    ‖e.updatedH b z - d.updatedH b z‖ ≤ J*r+h*E ∧
    ‖e.defect b Q z - d.defect b Q z‖ ≤ 2*(J*r+h*E) ∧
    ‖e.updatedQ b Q z - d.updatedQ b Q z‖ ≤ (1+r)^2*J+2*(1+r)*E*(L+h) := by
  obtain ⟨f,g⟩ := loss.residuals u twist qr room hz
  obtain ⟨f',g'⟩ := loss.residuals v twist qr room hz
  obtain ⟨p,_,m⟩ := loss.extent u twist room hz
  obtain ⟨p',_,m'⟩ := loss.extent v twist room hz
  obtain ⟨i,_,j⟩ := loss.separation u v twist room near hz
  have a := p.trans pr
  have a' := p'.trans ps
  have x := bound_dx (m.trans pr)
  have x' := bound_dx (m'.trans ps)
  have y := i.trans pe
  have y' := op_bound (j.trans pe)
  have t := jump z hz _ _ a' a y
  have same (w : ℂ) (hw : ‖w‖ ≤ r) :=
    jump z hz w w hw hw (by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans y)
  have k' := k.smooth z hz
  have l' := l.smooth z hz
  rw [f',f,Data.defect,Data.defect,g',g]
  refine ⟨taylor_gap (fun w hw => (l' w hw).1) (fun w hw => (k' w hw).1)
    (k.speed z hz) (fun w hw => (same w hw).1) a' a y,?_,?_⟩
  · rw [add_sub_add_comm]
    have tv := taylor_gap (fun w hw => (l' w hw).2) (fun w hw => (k' w hw).2)
      (k.twist z hz) (fun w hw => (same w hw).2) a' a y
    have m : ‖(e.V z (e.P b z) - (b:ℂ)) - (d.V z (d.P b z) - b)‖ ≤ J := by
      rw [sub_sub_sub_cancel_right]
      exact t.1
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add tv (prod_sub x' m y' (k.speed z hz _ a))).trans_eq (by ring)
  have sub : z ∈ Newton.strip s := by
    have w : s-σ-σ ≤ s := by linarith only [loss.step]
    exact ⟨hz.1.trans_le w,hz.2.trans_le w⟩
  have dv : ‖d.bend z (d.P b z)‖ ≤ L+h :=
    (norm_le_norm_sub_add _ (Q z)).trans
      ((add_le_add (k.twist z hz _ a) (twist.bound z sub)).trans_eq (add_comm _ _))
  have r' : ‖(1+dx (e.phase b Q) z)^2‖ ≤ (1+r)^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bump x') _
  exact prod_sub r' t.2 (squared_gap x' x y') dv

end Loss

end Predictor

end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
