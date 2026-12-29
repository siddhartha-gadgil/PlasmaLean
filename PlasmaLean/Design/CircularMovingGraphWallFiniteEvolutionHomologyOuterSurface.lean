/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterCollar

/-! # The radial trace on the outer torus determines the divergence of a test -/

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

include u

theorem outer_divergence (d : ContDiff ℝ 1 V) (k : HasCompactSupport V)
    (h : EqOn V id (range (Forms.torusMap v.S v.w))) :
    (∫ x in core v.S v.w, fieldDiv V x) = volume.real (core v.S v.w) * 3 := by
  obtain ⟨L,f,g,_,j⟩ := Interior.localize isOpen_univ v.dom.co (subset_univ _)
    (Subset.rfl (s := univ)) (V := id) (fun _ _ => contDiffAt_id)
  have a : ∀ x, ∃ w, fderiv ℝ (Forms.torusMap v.S v.w) x w =
      (V-L) (Forms.torusMap v.S v.w x) := by
    intro x
    have l : Forms.torusMap v.S v.w x ∈ closure (core v.S v.w) := by
      exact frontier_subset_closure ((Faces.last u).subset (mem_range_self x))
    exact ⟨0,by rw [map_zero,Pi.sub_apply,h (mem_range_self x),(j _ l).self_of_nhds,sub_self]⟩
  have e := Stress.core_div (W := V-L) v.dom.outer v.dom.oo v.dom.co (d.sub f) (k.sub g) a
  have c : fieldDiv (V-L) = fun x => fieldDiv V x - fieldDiv L x := by
    ext x
    rw [fieldDiv,fieldDiv,fieldDiv,fderiv_sub (d.differentiable one_ne_zero x)
      (f.differentiable one_ne_zero x),← trace_eq_div,← trace_eq_div,← trace_eq_div,map_sub]
  rw [c,integral_sub (Rest.div_int v.dom.co d) (Rest.div_int v.dom.co f)] at e
  rw [sub_eq_zero.mp e,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_congr_fun v.dom.oo.measurableSet
  intro x hx
  rw [fieldDiv,(j _ (subset_closure hx)).fderiv_eq,fderiv_id]
  norm_num [divOp,coordVec,Fin.sum_univ_succ]

theorem shell_divergence (d : ContDiff ℝ 1 V) (k : HasCompactSupport V)
    (h : EqOn V id (range (Forms.torusMap v.S v.w))) (f : EqOn V 0 (closure (core v.R v.z))) :
    (∫ x in core v.S v.w \ core v.R v.z, fieldDiv V x) = volume.real (core v.S v.w) * 3 := by
  have l := Stress.core_div v.dom.inner v.dom.oi v.dom.ci d k (fun x => ⟨0,by
    rw [map_zero, f (frontier_subset_closure ((Faces.first u).subset (mem_range_self x)))]
    rfl⟩)
  rw [setIntegral_sdiff v.dom.oi.measurableSet (Rest.div_int v.dom.co d)
    (subset_closure.trans v.nested),l,sub_zero,outer_divergence u d k h]

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
