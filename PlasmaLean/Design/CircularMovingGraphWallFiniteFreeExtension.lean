/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeBoundary

/-! # Extension by zero of a relative closed form -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

/-- No boundary curl in the extension by zero. -/
def BoundaryNull (D : Set Space) (P : Space → Space) :=
  ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ e : Space,
    (∫ x in D, fieldDiv (curlProbe P ψ e) x) = 0

theorem BoundaryNull.diff {S : Set Space}
    (a : BoundaryNull D P) (h : BoundaryNull S P) (c : ContDiff ℝ 1 P)
    (cp : IsCompact (closure D)) (s : MeasurableSet S) (sub : S ⊆ D) :
    BoundaryNull (D \ S) P := by
  intro ψ d k e
  have g : IntegrableOn (fieldDiv (curlProbe P ψ e)) D :=
    ((QSRank.continuous_fieldDiv (probe_smooth c d e)).continuousOn.integrableOn_compact
      cp).mono_set subset_closure
  rw [setIntegral_sdiff s g sub,a ψ d k e,h ψ d k e,sub_zero]

theorem BoundaryNull.closed (h : BoundaryNull D P) (c : ContDiff ℝ 1 P)
    (m : MeasurableSet D) (z : ∀ x ∈ D, fieldCurl P x = 0) :
    WeakClosed (D.indicator P) := by
  intro ψ d k e
  rw [← h ψ d k e,← integral_indicator m]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    have a : DifferentiableAt ℝ (fun y => cross e (P y)) x :=
      (crossBilinear e).differentiableAt.comp x (c.differentiable one_ne_zero x)
    unfold curlProbe
    rw [fieldDiv_smul (d.differentiable one_ne_zero x) a,
      RelBackground.div_cross_const P x (c.differentiable one_ne_zero x) e,z _ hx,
      inner_zero_right,neg_zero,mul_zero,add_zero]
    rfl
  rw [indicator_of_notMem hx,indicator_of_notMem hx]
  change fderiv ℝ ψ x (crossBilinear e 0) = _
  rw [map_zero,map_zero]

theorem BoundaryNull.wall (c : ContDiff ℝ 1 P) (off : tsupport P ⊆ W) :
    BoundaryNull W P := by
  intro ψ d k e
  have a := probe_smooth c d e
  have t : tsupport (curlProbe P ψ e) ⊆ tsupport P := by
    apply closure_mono
    intro x b
    by_contra n
    have z : P x = 0 := not_ne_iff.mp n
    exact b (by simp [curlProbe,z,cross,crossProduct])
  have u : ∀ x ∉ W, fieldDiv (curlProbe P ψ e) x = 0 := by
    intro x hx
    have z : x ∉ tsupport (curlProbe P ψ e) := fun h => hx (off (t h))
    rw [fieldDiv,fderiv_of_notMem_tsupport ℝ z]
    simp [divOp]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero u,
    integral_fieldDiv_eq_zero a (k.smul_right (f':= fun x => cross e (P x)))]

theorem null_core {R z : ℝ → ℝ → ℝ}
    (r : RegularMove Ψ) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (lab : movedPoint Ψ i = torusMap R z)
    (dom : Ψ '' core i.R i.z = core R z)
    (w : ContDiff ℝ 2 Φ) (t : ContDiff ℝ 2 χ)
    (e : EqOn Φ χ (range (torusMap R z))) (c : ContDiff ℝ 1 (discrepancy Φ χ Y)) :
    BoundaryNull (core R z) (discrepancy Φ χ Y) := by
  intro ψ d _ a
  rw [← dom,r.gauss i oi axis ci (probe_smooth c d a),zero_probe r lab w t e,neg_zero]

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
