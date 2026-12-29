/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCohomSlope

/-! # Joint size and secant bounds for angle and momentum corrections -/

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

variable {s b γ σ L A B T : ℝ} {d e : Data} {Q : Newton.Angular}

def size (γ σ L A : ℝ) := constant γ σ * (cost γ σ L*A)

theorem prod_sub {x y z w : ℂ} {U V W X : ℝ}
    (hx : ‖x‖ ≤ U) (hy : ‖y-w‖ ≤ V) (hz : ‖x-z‖ ≤ W) (hw : ‖w‖ ≤ X) :
    ‖x*y-z*w‖ ≤ U*V+W*X := by
  rw [show x*y-z*w=x*(y-w)+(x-z)*w by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
    (mul_le_mul hz hw (norm_nonneg _) ((norm_nonneg _).trans hz))

theorem op_bound {F G : Newton.Angular} {z : Newton.Angles}
    (h : ‖fderiv ℂ F z - fderiv ℂ G z‖ ≤ T) :
    ‖dx F z - dx G z‖ ≤ T := by
  simpa [dx,Prod.norm_def] using
    (fderiv ℂ F z - fderiv ℂ G z).le_of_opNorm_le h ((1,0) : Newton.Angles)

def Data.Near (d e : Data) (b s T : ℝ) :=
  ∀ z ∈ Newton.strip s, ‖e.energy z - d.energy z‖ ≤ T ∧
    ‖e.speed b z - d.speed b z‖ ≤ T

namespace Loss
variable (loss : Loss b γ σ) (h : d.OnStrip b s A) (g : e.OnStrip b s B)
    (twist : StripFunction s L Q) (room : 2*σ < s)

include loss h twist room

theorem extent {z : Newton.Angles} (hz : z ∈ Newton.strip (s-σ-σ)) :
    ‖d.P b z‖ ≤ size γ σ L A ∧ ‖d.phase b Q z‖ ≤ size γ σ L A ∧
    ‖fderiv ℂ (d.phase b Q) z‖ ≤ size γ σ L A := by
  have lt : σ < s := by linarith only [room,loss.step]
  have ps := loss.step.trans lt
  have k := loss.correction (loss.drive h twist room) (by linarith only [room])
  refine ⟨?_,k.1.bound _ hz,(k.2.2 _ hz).2⟩
  have n : 0 ≤ L := (norm_nonneg _).trans (twist.bound 0 (by simp [Newton.strip,ps]))
  have i : 0 ≤ A := (norm_nonneg _).trans (h.h.bound 0 (by simp [Newton.strip,ps]))
  refine (((loss.first_column h.h lt).restrict (sub_le_self _ loss.step.le)).bound _ hz).trans ?_
  apply mul_le_mul_of_nonneg_left _ loss.positive.le
  have q : 1 ≤ cost γ σ L := le_add_of_nonneg_right (mul_nonneg n loss.positive.le)
  exact le_mul_of_one_le_left i q

include g

theorem separation (r : d.Near e b s T) {z : Newton.Angles} (hz : z ∈ Newton.strip (s-σ-σ)) :
    ‖e.P b z - d.P b z‖ ≤ size γ σ L T ∧
    ‖e.phase b Q z - d.phase b Q z‖ ≤ size γ σ L T ∧
    ‖fderiv ℂ (e.phase b Q) z - fderiv ℂ (d.phase b Q) z‖ ≤ size γ σ L T := by
  have lt : σ < s := by linarith only [loss.step,room]
  have ps := loss.step.trans lt
  have n : 0 ≤ L := (norm_nonneg _).trans (twist.bound 0 (by simp [Newton.strip,ps]))
  have p : 0 ≤ T := (norm_nonneg _).trans (r 0 (by simp [Newton.strip,ps])).1
  have sub {u : ℝ} {w : Newton.Angles} (hw : w ∈ Newton.strip (u-σ)) : w ∈ Newton.strip u :=
    ⟨hw.1.trans_le (sub_le_self _ loss.step.le),hw.2.trans_le (sub_le_self _ loss.step.le)⟩
  have bd (w) (hw : w ∈ Newton.strip (s-σ)) : ‖e.P b w - d.P b w‖ ≤ constant γ σ * T :=
    op_bound (loss.difference g.h h.h lt (fun z hz => (r z hz).1) hw).2
  refine ⟨(bd _ (sub hz)).trans ?_,loss.difference (loss.drive g twist room)
    (loss.drive h twist room) (by linarith only [room]) ?_ hz⟩
  · apply mul_le_mul_of_nonneg_left _ loss.positive.le
    have q : 1 ≤ cost γ σ L := le_add_of_nonneg_right (mul_nonneg n loss.positive.le)
    exact le_mul_of_one_le_left p q
  intro w hw
  unfold Data.drive
  rw [add_sub_add_comm,← mul_sub,show cost γ σ L*T=T+L*(constant γ σ*T) by unfold cost; ring]
  refine (norm_add_le _ _).trans (add_le_add (r w (sub hw)).2 ?_)
  rw [norm_mul]
  exact mul_le_mul (twist.bound _ (sub hw)) (bd w hw) (norm_nonneg _) n

end Loss

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
