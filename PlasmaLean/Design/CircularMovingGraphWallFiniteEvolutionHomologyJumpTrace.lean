/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpWeak

/-! # A trace determines the divergence integral across the embedded interface -/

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

namespace Jump

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {φ : Space → ℝ} {k T : ℝ} {P : ℝ → Space ≃ₜ Space}

variable {m : Paths} {r : ℝ} {c : Space} {Ω : Set Space} {X V : Space → Space}


include u

theorem divergence (d : ContDiff ℝ 1 V) (k : HasCompactSupport V)
    (h : EqOn V id (range (Forms.torusMap v.R v.z))) :
    (∫ x in core v.R v.z, fieldDiv V x) = volume.real (core v.R v.z) * 3 := by
  obtain ⟨L,f,g,_,j⟩ := Interior.localize isOpen_univ v.dom.ci (subset_univ _)
    (Subset.rfl (s := univ)) (V := id) (fun _ _ => contDiffAt_id)
  have a : ∀ x, ∃ w, fderiv ℝ (Forms.torusMap v.R v.z) x w =
      (V-L) (Forms.torusMap v.R v.z x) := by
    intro x
    have l : Forms.torusMap v.R v.z x ∈ closure (core v.R v.z) := by
      exact frontier_subset_closure ((Faces.first u).subset (mem_range_self x))
    exact ⟨0,by rw [map_zero,Pi.sub_apply,h (mem_range_self x),(j _ l).self_of_nhds,sub_self]⟩
  have e := Stress.core_div (W := V-L) v.dom.inner v.dom.oi v.dom.ci (d.sub f) (k.sub g) a
  have c : fieldDiv (V-L) = fun x => fieldDiv V x - fieldDiv L x := by
    ext x
    rw [fieldDiv,fieldDiv,fieldDiv,fderiv_sub (d.differentiable one_ne_zero x)
      (f.differentiable one_ne_zero x),← trace_eq_div,← trace_eq_div,← trace_eq_div,map_sub]
  rw [c,integral_sub (Rest.div_int v.dom.ci d) (Rest.div_int v.dom.ci f)] at e
  rw [sub_eq_zero.mp e,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_congr_fun v.dom.oi.measurableSet
  intro x hx
  rw [fieldDiv,(j _ (subset_closure hx)).fderiv_eq,fderiv_id]
  norm_num [divOp,coordVec,Fin.sum_univ_succ]

end Jump

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
