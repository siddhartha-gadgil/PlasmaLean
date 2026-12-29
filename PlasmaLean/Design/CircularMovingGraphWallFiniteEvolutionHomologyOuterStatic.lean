/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterSurface

/-! # The reference radial plasma work is an outer-sheet quantity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}


theorem first_sub (c : ContDiff ℝ 1 V) (B : Space → Space) (p : ℝ) :
    first (id - V) B p = fun x => first id B p x - first V B p x := by
  ext x
  simp only [first,fieldDiv,fderiv_sub differentiableAt_id (c.differentiable one_ne_zero x),
    ← trace_eq_div,map_sub]
  rw [show (fderiv ℝ id x - fderiv ℝ V x) (B x) =
    fderiv ℝ id x (B x) - fderiv ℝ V x (B x) from rfl,inner_sub_left]
  ring

include u

theorem surface_work (d : ContDiff ℝ 1 V) (h : EqOn V id (range (Forms.torusMap v.S v.w)))
    (f : EqOn V 0 (closure (core v.R v.z))) :
    (∫ x in core v.S v.w \ core v.R v.z, first V v.G (μ*q) x) = virial v μ p q := by
  have t : Test v W rest 0 id (id-V) 0 := by
    refine ⟨fun _ _ => contDiffAt_id,fun _ _ => (contDiff_id.sub d).contDiffAt,
      fun _ _ => contDiffAt_const,?_,?_,fun _ _ => rfl⟩
    · intro x
      refine ⟨0,?_⟩
      have e := f (frontier_subset_closure ((Faces.first u).subset (mem_range_self x)))
      rw [map_zero]
      change 0 = Forms.torusMap v.R v.z x - (Forms.torusMap v.R v.z x - V (Forms.torusMap v.R v.z x))
      rw [show V (Forms.torusMap v.R v.z x) = 0 from e,sub_zero,sub_self]
    intro x
    refine ⟨0,?_⟩
    rw [map_zero]
    change 0 = (Forms.torusMap v.S v.w x - V (Forms.torusMap v.S v.w x)) - 0
    rw [show V (Forms.torusMap v.S v.w x) = _ from h (mem_range_self x),id,sub_self,sub_self]
  have j := Rest.momentum u 1 1 2 0 _ _ _ t
  rw [show rest.shell = rest.inner from rfl,Rest.work,Rest.work] at j
  have g := middle_side u
  have z (L : Space → Space) (l : ContDiff ℝ 1 L) :
      IntegrableOn (first L v.G (μ*q)) (core v.S v.w \ core v.R v.z) :=
    first_integrable g.cp g.md (side_mem g) (continuousOn_const (c:=μ*q))
      (fun _ _ => l.contDiffAt)
  have y : first 0 (H+v.correction.Y) 0 = 0 := by ext; simp [first,fieldDiv,divOp]
  rw [y] at j
  simp only [rest,Homeomorph.refl_apply,image_id,Pi.zero_apply,integral_zero,add_zero] at j
  rw [first_sub d,integral_sub (z id contDiff_id) (z V d)] at j
  unfold virial
  linarith only [j]

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
