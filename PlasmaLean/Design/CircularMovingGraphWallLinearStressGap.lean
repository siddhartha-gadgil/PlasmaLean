/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressIntersections

/-! # In the open gap only the outer surface contributes to the work -/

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
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable (e : Strain u s) {x : s.V}

theorem exterior_curl (A : Regular (e.B₃ x) 0) :
    ∀ᵐ y ∂volume.restrict (Exterior v W), fieldCurl A.q y = 0 :=
  curl_free (compact u) (WallPath.outer_side u).md
    (middle_ae o u.ref.oo u.reg u.outer v.dom.oo u.wall.op)
    (fun _ hz => Audit.orthogonal u s e x hz) A.magnetic A.read

theorem gap_work {V : Space → Space} (A : Regular (e.B₃ x) 0)
    (c : ContDiff ℝ 1 V) (t : tsupport V ⊆ W) :
    magnetic (Exterior v W) (H + v.correction.Y) (e.B₃ x) μ V =
      -boundary Ψ o (traceP Ψ o (H + v.correction.Y) A μ 0) (Audit.component Ψ o V) := by
  have a := WallPath.outer_side u
  obtain ⟨Z,k⟩ := extend a
  have m : Momentum (H + v.correction.Y) A 0 μ 0 0 := by
    filter_upwards [exterior_curl u s e A] with y hy
    simp [force,hy,cross,crossProduct]
  have j := boundary_work a k A m c
  rw [weakWork,zero_mul,zero_mul,add_zero,sub_zero] at j
  refine j.trans ?_
  have r := work_cont (μ := μ) (τ := 0) k.smooth A.magnetic A.smooth c
  have y := u.reg.gauss o u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co r
  rw [u.outer] at y
  rw [setIntegral_sdiff v.dom.oo.measurableSet
    (((continuous_fieldDiv r).continuousOn.integrableOn_compact u.wall.cp).mono_set subset_closure)
    (subset_closure.trans u.gap),compact_div u.wall.cp r ((work_support A Z μ 0 V).trans t),
    y,trace_work u.reg k (faces u).2.2.2 (tangents u).2.2.2 A μ 0 rfl,neg_neg,zero_sub]

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
