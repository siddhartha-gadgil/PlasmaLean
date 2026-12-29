/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorPair

/-! # Analytic angular inverse and preservation of the real torus -/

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
variable {w : ℝ} {i j : Newton.Angular}

def Data.label (d : Data) (b : ℝ) (Q : Newton.Angular) : Newton.Angular :=
  fun z => z.1 + d.phase b Q z

def lift (i : Newton.Angular) (z : Newton.Angles) : Newton.Angles := (i z,z.2)

structure Inverse (d : Data) (b : ℝ) (Q : Newton.Angular) (w r : ℝ)
    (i : Newton.Angular) : Prop where
  analytic : AnalyticOnNhd ℂ i (Newton.strip (w/2))
  real : RealTrace i
  right : ∀ z ∈ Newton.strip (w/2), d.label b Q (lift i z) = z.1
  close : ∀ z ∈ Newton.strip (w/2), lift i z ∈ closedBall z r
  unique : ∀ z ∈ Newton.strip (w/2), ∀ p : ℂ, (p,z.2) ∈ Newton.strip w →
    d.label b Q (p,z.2) = z.1 → p = i z

theorem interior {z : Newton.Angles} (ps : 0 < w) (sm : r < w/8)
    (hz : z ∈ Newton.strip (w/2)) :
    closedBall z r ⊆ Newton.strip (w-w/4) := by
  intro y hy
  have m := smaller (show w/2 ≤ w-w/4-r by linarith) hz
  rw [mem_closedBall,dist_eq_norm] at hy
  simpa only [add_sub_cancel] using strip_add m hy

theorem inside {z : Newton.Angles} (ps : 0 < w) (sm : r < w/8)
    (hz : z ∈ Newton.strip (w/2)) : closedBall z r ⊆ Newton.strip w :=
  fun _ hx => smaller (by linarith : w-w/4 ≤ w) (interior ps sm hz hx)

namespace Loss

theorem inverse (loss : Loss b γ σ) (u : d.OnStrip b s A)
    (twist : StripFunction s L Q) (qr : RealTrace Q) (room : 2*σ < s)
    (pr : size γ σ L A ≤ r) (sm : r < (s-σ-σ)/8) (half : r ≤ 1/2) :
    ∃ i, Inverse d b Q (s-σ-σ) r i := by
  have p : 0 < s-σ-σ := by linarith
  have a := loss.shifted u twist room
  have n : 0 ≤ constant γ σ * (cost γ σ L*A) :=
    (norm_nonneg _).trans (a.bound 0 (by simp [Newton.strip,p]))
  have an : AnalyticOnNhd ℂ (d.label b Q) (Newton.strip (s-σ-σ)) :=
    fun z hz => analyticAt_fst.add (strip_analytic p n a _ hz)
  have c (z) (hz : z ∈ Newton.strip (s-σ-σ)) : dist (d.label b Q z) z.1 ≤ r := by
    simpa [Data.label,dist_eq_norm] using (a.bound _ hz).trans pr
  have v (z) (hz : z ∈ Newton.strip (s-σ-σ)) :
      ‖fderiv ℂ (d.label b Q) z - ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1/2 := by
    have e : HasFDerivAt (d.label b Q)
        (ContinuousLinearMap.fst ℂ ℂ ℂ + fderiv ℂ (d.phase b Q) z) z :=
      hasFDerivAt_fst.add (a.hol _ hz).hasFDerivAt
    rw [e.fderiv,add_sub_cancel_left]
    exact (loss.extent u twist room hz).2.2.trans (pr.trans half)
  have re : RealTrace (d.label b Q) := by
    intro x y
    simp [Data.label,(loss.real u twist qr room).2.2.1 x y]
  obtain ⟨i,h,real,eq⟩ := scaled_inverse p an c v sm re
  refine ⟨i,h,real,fun z hz => (eq _ hz).1,?_,?_⟩
  · intro z hz
    simpa [lift,mem_closedBall,Prod.dist_eq,(n.trans pr)] using (eq _ hz).2.1
  intro z hz a ha ea
  exact scaled_inverse_unique p an c v sm re hz ha (eq _ hz).2.2 ea (eq _ hz).1

end Loss

end Predictor

end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
