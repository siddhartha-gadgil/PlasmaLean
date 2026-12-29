/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorRegular

/-! # Joint predictor budget at common analytic coordinates on the two sheets -/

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

/-- The absolute residual and the secant of the residual are charged
separately. The latter includes the motion of the inverse chart. -/
def errorPrice (w r h E J : ℝ) := J*r+h*E + (h*r/(w/4))*(2*E)

def twistPrice (w L r h E J : ℝ) :=
  (1+r)^2*J+2*(1+r)*E*(L+h) + ((1+r)^2*(L+h)/(w/4))*(2*E)

structure Joint (d e : Data) (b : ℝ) (Q i j : Newton.Angular) (w L r h E J : ℝ) : Prop where
  left : Inverse d b Q w r i
  right : Inverse e b Q w r j
  energy : ∀ z ∈ Newton.strip (w/2), ‖d.updatedH b (lift i z)‖ ≤ h*r ∧
    ‖e.updatedH b (lift j z) - d.updatedH b (lift i z)‖ ≤ errorPrice w r h E J
  speed : ∀ z ∈ Newton.strip (w/2), ‖d.defect b Q (lift i z)‖ ≤ 2*h*r ∧
    ‖e.defect b Q (lift j z) - d.defect b Q (lift i z)‖ ≤ 2*errorPrice w r h E J
  twist : ∀ z ∈ Newton.strip (w/2), ‖d.updatedQ b Q (lift i z)‖ ≤ (1+r)^2*(L+h) ∧
    ‖e.updatedQ b Q (lift j z) - d.updatedQ b Q (lift i z)‖ ≤ twistPrice w L r h E J

theorem Loss.joint (loss : Loss b γ σ) (u : d.OnStrip b s A) (v : e.OnStrip b s B)
    (twist : StripFunction s L Q) (qr : RealTrace Q) (room : 2*σ < s)
    (near : d.Near e b s T) (c : d.Regular b (s-σ-σ) Q)
    (k : d.Fiber b (s-σ-σ) r h Q) (l : e.Fiber b (s-σ-σ) r h Q)
    (jump : d.Varies e (s-σ-σ) r E J)
    (pr : size γ σ L A ≤ r) (ps : size γ σ L B ≤ r) (pe : size γ σ L T ≤ E)
    (sm : r < (s-σ-σ)/8) (half : r ≤ 1/2) :
    ∃ i j, Joint d e b Q i j (s-σ-σ) L r h E J := by
  obtain ⟨i,a⟩ := loss.inverse u twist qr room pr sm half
  obtain ⟨j,f⟩ := loss.inverse v twist qr room ps sm half
  have pw : 0 < s-σ-σ := by linarith only [room]
  have bd := fun z hz => loss.errors u twist qr room k pr (z:=z) hz
  have gap := fun z hz => loss.error_gaps u v twist qr room near k l jump pr ps pe (z:=z) hz
  have t := fun z hz => loss.inverse_gap u v twist room near a f pr sm half pe (z:=z) hz
  refine ⟨i,j,a,f,?_,?_,?_⟩
  · intro z hz
    exact ⟨(bd _ (inside pw sm hz (a.close z hz))).1,
      transport pw c.energy (fun y hy => (bd y hy).1) (fun y hy => (gap y hy).1)
        sm hz (a.close z hz) (f.close z hz) (t z hz)⟩
  · intro z hz
    refine ⟨(bd _ (inside pw sm hz (a.close z hz))).2.1,?_⟩
    refine (transport pw c.speed (fun y hy => (bd y hy).2.1) (fun y hy => (gap y hy).2.1)
        sm hz (a.close z hz) (f.close z hz) (t z hz)).trans_eq ?_
    unfold errorPrice
    ring
  intro z hz
  exact ⟨(bd _ (inside pw sm hz (a.close z hz))).2.2,
    transport pw c.twist (fun y hy => (bd y hy).2.2) (fun y hy => (gap y hy).2.2)
      sm hz (a.close z hz) (f.close z hz) (t z hz)⟩

end Predictor

end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
