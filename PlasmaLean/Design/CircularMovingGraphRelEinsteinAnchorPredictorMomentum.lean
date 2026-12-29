/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorScales

/-! # Taylor secants along the momentum fibers -/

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

variable {f g f' g' : ℂ → ℂ} {p q c : ℂ} {r h E J : ℝ}

def remainder (f : ℂ → ℂ) (c p : ℂ) := f p - f 0 - c*p

theorem fiber (df : ∀ u, ‖u‖ ≤ r → HasDerivAt f (f' u) u)
    (bd : ∀ u, ‖u‖ ≤ r → ‖f' u - c‖ ≤ h) (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r) :
    ‖remainder f c p - remainder f c q‖ ≤ h*‖p-q‖ := by
  have d (u : ℂ) (hu : u ∈ closedBall (0:ℂ) r) : HasDerivAt (remainder f c) (f' u-c) u := by
    have v := ((df _ (by simpa using hu)).sub_const (f 0)).sub ((hasDerivAt_id' u).const_mul c)
    rw [mul_one] at v
    exact v
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (d u hu).hasDerivWithinAt) (fun u hu => bd u (by simpa using hu))
    (by simpa using hq) (by simpa using hp)

theorem taylor (df : ∀ u, ‖u‖ ≤ r → HasDerivAt f (f' u) u)
    (bd : ∀ u, ‖u‖ ≤ r → ‖f' u - c‖ ≤ h) (hp : ‖p‖ ≤ r) :
    ‖remainder f c p‖ ≤ h*r := by
  have p₀ : ‖(0:ℂ)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg _).trans hp
  have b := fiber df bd hp p₀
  simp [remainder] at b
  exact b.trans (mul_le_mul_of_nonneg_left hp ((norm_nonneg _).trans (bd p hp)))

theorem taylor_gap (df : ∀ u, ‖u‖ ≤ r → HasDerivAt f (f' u) u)
    (dg : ∀ u, ‖u‖ ≤ r → HasDerivAt g (g' u) u)
    (bd : ∀ u, ‖u‖ ≤ r → ‖g' u - c‖ ≤ h)
    (jump : ∀ u, ‖u‖ ≤ r → ‖f' u - g' u‖ ≤ J)
    (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r) (gap : ‖p-q‖ ≤ E) :
    ‖remainder f c p - remainder g c q‖ ≤ J*r+h*E := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (remainder g c p) _).trans (add_le_add ?_
    ((fiber dg bd hp hq).trans (mul_le_mul_of_nonneg_left gap ((norm_nonneg _).trans (bd q hq)))))
  have z : remainder f c p - remainder g c p = remainder (fun u => f u-g u) 0 p := by
    unfold remainder
    ring
  rw [z]
  apply taylor (f' := fun u => f' u-g' u) _ _ hp
  · exact fun u hu => (df u hu).sub (dg u hu)
  intro u hu
  simpa using jump u hu

namespace Data

def bend (d : Data) (z : Newton.Angles) := deriv (d.V z)

def metric {t m M β : ℝ} (S : MetricSheet t m M β) : Data where
  H z p := S.H z (z.1,p)
  V z p := S.V z (z.1,p)

theorem fibers_metric {t m M β : ℝ} {S : MetricSheet t m M β} {z : Newton.Angles} {u : ℂ}
    (a : S.HolAt z (z.1,u)) :
    HasDerivAt ((metric S).H z) ((metric S).V z u) u ∧
    HasDerivAt ((metric S).V z) ((metric S).bend z u) u ∧
    (metric S).bend z u = S.bend z (z.1,u) := by
  obtain ⟨dh,dv,eh,ev⟩ := a.deriv
  have line : HasDerivAt (fun p : ℂ => (z.1,p)) (0,1) u :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' u)
  have hh := dh.hasFDerivAt.comp_hasDerivAt u line
  have vv := dv.hasFDerivAt.comp_hasDerivAt u line
  simp only [eh,ev] at hh vv
  exact ⟨hh,vv.differentiableAt.hasDerivAt,vv.deriv⟩

end Data

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
