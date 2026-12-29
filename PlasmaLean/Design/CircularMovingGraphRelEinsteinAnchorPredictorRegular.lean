/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorTransport

/-! # Holomorphy of corrected energies, angular speeds and twists on metric sheets -/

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

structure Data.Regular (d : Data) (b w : ℝ) (Q : Newton.Angular) : Prop where
  energy : ∀ z ∈ Newton.strip w, DifferentiableAt ℂ (d.updatedH b) z
  speed : ∀ z ∈ Newton.strip w, DifferentiableAt ℂ (d.defect b Q) z
  twist : ∀ z ∈ Newton.strip w, DifferentiableAt ℂ (d.updatedQ b Q) z

def Admissible (S : MetricSheet t m M β) (b w : ℝ) : Prop :=
  ∀ z ∈ Newton.strip w, S.HolAt z (z.1,(Data.metric S).P b z)

theorem coordinate {f : Newton.Angular} (a : StripFunction s A f)
    (v : Newton.Angles) {z : Newton.Angles} (hz : z ∈ Newton.strip s) :
    DifferentiableAt ℂ (fun p => fderiv ℂ f p v) z :=
  (((a.second hz).fderiv_right (m:=1) (by norm_num)).clm_apply
    contDiffAt_const).differentiableAt one_ne_zero

theorem Loss.regular (loss : Loss b γ σ) (u : (Data.metric S).OnStrip b s A)
    (twist : StripFunction s L Q) (room : 2*σ < s) (h : Admissible S b (s-σ-σ)) :
    (Data.metric S).Regular b (s-σ-σ) Q := by
  let d := Data.metric S
  let Y := fun z : Newton.Angles => (z.1,d.P b z)
  have a := ((loss.correction u.h (by linarith only [room,loss.step])).1).restrict
    (show s-σ-σ ≤ s-σ from sub_le_self _ loss.step.le)
  have f := loss.shifted u twist room
  have c (z) (hz : z ∈ Newton.strip (s-σ-σ)) :=
    MetricSheet.HolAt.along (Z:=id) (W:=Y) (p:=z) (h z hz) differentiableAt_id
      (differentiableAt_fst.prodMk (coordinate a (1,0) hz))
  constructor
  · intro z hz
    exact (((c z hz).1.add (coordinate a (0,1) hz)).sub_const _)
  · intro z hz
    have m := (coordinate f (1,0) hz).const_add (1:ℂ)
    exact (((m.mul (c z hz).2.1).add (coordinate f (0,1) hz)).sub_const _)
  intro z hz
  have m := (coordinate f (1,0) hz).const_add (1:ℂ)
  have k : DifferentiableAt ℂ (fun z => d.bend z (d.P b z)) z := by
    refine (c z hz).2.2.congr_of_eventuallyEq ?_
    filter_upwards [(Newton.strip_open _).eventually_mem hz] with y hy
    exact (Data.fibers_metric (h _ hy)).2.2
  exact (m.pow 2).mul k

theorem Admissible.of_disk (h : ∀ z ∈ Newton.strip (s-σ-σ), ∀ p : ℂ, ‖p‖ ≤ r →
      S.HolAt z (z.1,p))
    (loss : Loss b γ σ) (u : (Data.metric S).OnStrip b s A)
    (twist : StripFunction s L Q) (room : 2*σ < s) (pr : size γ σ L A ≤ r) :
    Admissible S b (s-σ-σ) :=
  fun z hz => h z hz _ ((loss.extent u twist room hz).1.trans pr)

end Predictor

end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
