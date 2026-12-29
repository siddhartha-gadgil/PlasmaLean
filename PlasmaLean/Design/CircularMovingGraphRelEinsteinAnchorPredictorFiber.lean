/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorMomentum

/-! # Twist and residuals at the corrected momentum -/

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

variable {s b γ σ L A T r h E J : ℝ} {d e : Data} {Q : Newton.Angular}

namespace Data

/-- Values and first two momentum derivatives on a transverse disk.
Only the unperturbed angular chart is needed for these tests. -/
structure Fiber (d : Data) (b s r h : ℝ) (Q : Newton.Angular) : Prop where
  smooth : ∀ z ∈ Newton.strip s, ∀ p : ℂ, ‖p‖ ≤ r →
    HasDerivAt (d.H z) (d.V z p) p ∧ HasDerivAt (d.V z) (d.bend z p) p
  speed : ∀ z ∈ Newton.strip s, ∀ p : ℂ, ‖p‖ ≤ r → ‖d.V z p - (b:ℂ)‖ ≤ h
  twist : ∀ z ∈ Newton.strip s, ∀ p : ℂ, ‖p‖ ≤ r → ‖d.bend z p - Q z‖ ≤ h

/-- Secants of speed and twist over nearby points in the two disks. -/
def Varies (d e : Data) (s r E J : ℝ) : Prop :=
  ∀ z ∈ Newton.strip s, ∀ p q : ℂ, ‖p‖ ≤ r → ‖q‖ ≤ r → ‖p-q‖ ≤ E →
    ‖e.V z p - d.V z q‖ ≤ J ∧ ‖e.bend z p - d.bend z q‖ ≤ J

def defect (d : Data) (b : ℝ) (Q : Newton.Angular) : Newton.Angular :=
  fun z => d.updatedV b Q z - d.predicted b Q

def updatedQ (d : Data) (b : ℝ) (Q : Newton.Angular) : Newton.Angular :=
  fun z => (1 + dx (d.phase b Q) z)^2 * d.bend z (d.P b z)

end Data

theorem bound_dx {u : Newton.Angular} {z : Newton.Angles} (h : ‖fderiv ℂ u z‖ ≤ r) :
    ‖dx u z‖ ≤ r := by
  simpa [dx,Prod.norm_def] using (fderiv ℂ u z).le_of_opNorm_le h ((1,0):Newton.Angles)

theorem bump {x : ℂ} (p : ‖x‖ ≤ r) : ‖1+x‖ ≤ 1+r := by
  simpa only [norm_one] using (norm_add_le (1:ℂ) x).trans (add_le_add_right p _)

namespace Loss

variable (loss : Loss b γ σ) (u : d.OnStrip b s A)
    (twist : StripFunction s L Q) (qr : RealTrace Q) (room : 2*σ < s)

include loss u twist qr room

theorem errors (k : d.Fiber b (s-σ-σ) r h Q) (pr : size γ σ L A ≤ r)
    {z : Newton.Angles} (hz : z ∈ Newton.strip (s-σ-σ)) :
    ‖d.updatedH b z‖ ≤ h*r ∧ ‖d.defect b Q z‖ ≤ 2*h*r ∧
    ‖d.updatedQ b Q z‖ ≤ (1+r)^2*(L+h) := by
  obtain ⟨f,g⟩ := loss.residuals u twist qr room hz
  obtain ⟨p,_,m⟩ := loss.extent u twist room hz
  have q := p.trans pr
  have j := bound_dx (m.trans pr)
  have v := k.smooth z hz
  rw [f,Data.defect,g]
  refine ⟨taylor (fun w hw => (v w hw).1) (k.speed z hz) q,?_,?_⟩
  · have l := taylor (fun w hw => (v w hw).2) (k.twist z hz) q
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,show 2*h*r=h*r+r*h by ring]
    exact add_le_add l (mul_le_mul j (k.speed z hz _ q) (norm_nonneg _)
      ((norm_nonneg _).trans j))
  have sub : z ∈ Newton.strip s := by
    have w : s-σ-σ ≤ s := by linarith only [loss.step]
    exact ⟨hz.1.trans_le w,hz.2.trans_le w⟩
  have a := (norm_le_norm_sub_add (d.bend z (d.P b z)) (Q z)).trans
    (add_le_add (k.twist z hz _ q) (twist.bound z sub))
  rw [Data.updatedQ,norm_mul,norm_pow,add_comm L]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (bump j) _) a
    (norm_nonneg _) (sq_nonneg _)

end Loss

end Predictor

end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
