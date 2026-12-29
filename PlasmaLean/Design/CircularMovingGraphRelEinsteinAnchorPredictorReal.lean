/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorBudget

/-! # Analytic continuation of the predictor from the measured real angle change -/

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
variable {w : ℝ}

def ZeroRegular (R : MetricSheet t m M β) (s : ℝ) : Prop :=
  ∀ z ∈ Newton.strip s, R.HolAt z (z.1,0)

theorem ZeroRegular.hol (a : ZeroRegular R s) {z : Newton.Angles} (hz : z ∈ Newton.strip s) :
    DifferentiableAt ℂ (fun z : Newton.Angles => R.H z (z.1,0)) z ∧
    DifferentiableAt ℂ (fun z : Newton.Angles => R.V z (z.1,0)) z ∧
    DifferentiableAt ℂ (curvature R) z := by
  have e := MetricSheet.HolAt.along (Z:=id) (W:=fun z : Newton.Angles => (z.1,0))
    (p:=z) (a _ hz) differentiableAt_id (differentiableAt_fst.prodMk (differentiableAt_const _))
  refine ⟨e.1,e.2.1,e.2.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [(Newton.strip_open _).eventually_mem hz] with y hy
  exact (a _ hy).deriv.2.2.2

theorem ZeroRegular.average (a : ZeroRegular R s) (p : 0 < s) :
    Continuous (fun z : Plane => curvature R (z.1,z.2)) ∧
    mean (curvature R) = ((mean (curvature R)).re : ℂ) := by
  have h (x y : ℝ) : ((x:ℂ),(y:ℂ)) ∈ Newton.strip s := by simp [Newton.strip,p]
  constructor
  · have e : Continuous (fun z : Plane => ((z.1:ℂ),(z.2:ℂ))) :=
      (Complex.continuous_ofReal.comp continuous_fst).prodMk
        (Complex.continuous_ofReal.comp continuous_snd)
    exact continuous_iff_continuousAt.mpr fun z =>
      (a.hol (h z.1 z.2)).2.2.continuousAt.comp (f:=fun z : Plane => ((z.1:ℂ),(z.2:ℂ)))
        e.continuousAt
  refine Complex.ext rfl (mean_real (fun x y => ?_))
  rw [curvature,(a _ (h x y)).deriv.2.2.2]
  exact ((a _ (h x y)).real rfl rfl).2.2

/-- Equality on the real torus suffices. The input identifies the actual
zero section after a coordinate change, including its two momentum derivatives. -/
def Transfer (d : Data) (R : MetricSheet t m M β) (b : ℝ) (Q : Newton.Angular) : Prop :=
  ∀ x y : ℝ, let z : Newton.Angles := (x,y)
    let v := lift (d.label b Q) z
    R.H v (v.1,0) = d.updatedH b z ∧
    R.V v (v.1,0) = d.updatedV b Q z ∧
    curvature R v = d.updatedQ b Q z

theorem Transfer.on_strip (eq : Transfer d R b Q) (a : ZeroRegular R s)
    (ps : 0 < s) (sub : s ≤ w/2) (sm : r < w/8)
    (c : d.Regular b w Q) (v : Inverse d b Q w r i) :
    ∀ z ∈ Newton.strip s, R.H z (z.1,0) = d.updatedH b (lift i z) ∧
      R.V z (z.1,0) - d.predicted b Q = d.defect b Q (lift i z) ∧
      curvature R z = d.updatedQ b Q (lift i z) := by
  have m (z) (hz : z ∈ Newton.strip s) : lift i z ∈ Newton.strip w :=
    inside (by linarith only [ps,sub]) sm (smaller sub hz) (v.close _ (smaller sub hz))
  have k (z) (hz : z ∈ Newton.strip s) : DifferentiableAt ℂ (lift i) z :=
    (v.analytic z (smaller sub hz)).differentiableAt.prodMk differentiableAt_snd
  have real (x y : ℝ) :
      let z : Newton.Angles := (x,y)
      R.H z (z.1,0) = d.updatedH b (lift i z) ∧
      R.V z (z.1,0) - d.predicted b Q = d.defect b Q (lift i z) ∧
      curvature R z = d.updatedQ b Q (lift i z) := by
    intro z
    have h : z ∈ Newton.strip (w/2) := by
      simp [z,Newton.strip,ps.trans_le sub]
    have e : (((i z).re:ℂ),(y:ℂ)) = lift i z :=
      Prod.ext (Complex.ext rfl (v.real x y).symm) rfl
    have l := eq (i z).re y
    dsimp only at l
    have n : lift (d.label b Q) (lift i z) = z := Prod.ext (v.right _ h) rfl
    rw [e,n] at l
    exact ⟨l.1,congrArg (fun t => t - (d.predicted b Q:ℂ)) l.2.1,l.2.2⟩
  intro z hz
  exact ⟨strip_identity (fun _ h => (a.hol h).1)
      (fun x h => (c.energy _ (m x h)).comp x (k x h)) (fun x y => (real x y).1) _ hz,
    strip_identity (fun _ h => (a.hol h).2.1.sub_const (d.predicted b Q:ℂ))
      (fun x h => (c.speed _ (m x h)).comp x (k x h)) (fun x y => (real x y).2.1) _ hz,
    strip_identity (fun _ h => (a.hol h).2.2)
      (fun x h => (c.twist _ (m x h)).comp x (k x h)) (fun x y => (real x y).2.2) _ hz⟩

end Predictor

end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
