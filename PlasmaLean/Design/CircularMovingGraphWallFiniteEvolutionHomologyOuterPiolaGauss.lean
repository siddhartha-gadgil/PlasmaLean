/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterPiolaDiv

/-! # Gauss on arbitrary material regions, including a locally regular shell chart -/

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

namespace Slip

open Outer.Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem represent (a : Regular R) (p : Oriented R t D) (k : ContDiff ℝ 1 V)
    (cp : IsCompact (closure D)) (md : MeasurableSet D) :
    ∃ Y, Approximates D Y (fluxPull (R t) V) (∫ y in R t '' D, fieldDiv V y) := by
  let Ω := {x | 0 < Material.J R t x}
  have j : Continuous (Material.J R t) :=
    (smooth_J a).continuous.comp (continuous_const.prodMk continuous_id)
  have o : IsOpen Ω := isOpen_lt continuous_const j
  have h : closure D ⊆ Ω := fun x hx => p x hx
  have d : ContDiffOn ℝ 1 (fluxPull (R t) V) Ω :=
    fun x hx => (pull_div a hx k).1.contDiffWithinAt
  obtain ⟨Y,b,_,e⟩ := cut_regular cp o h (by norm_num) d
  have f : EqOn Y (fluxPull (R t) V) (closure D) := fun x hx => (e x hx).self_of_nhds
  refine ⟨Y,Approximates.congr ?_ f⟩
  have i : (∫ y in R t '' D, fieldDiv V y) = ∫ x in D, fieldDiv Y x := by
    have c : ContDiff ℝ 2 (R t) := a.comp (contDiff_const.prodMk contDiff_id)
    have f (x : Space) (_ : x ∈ D) :=
      (c.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume md f (R t).injective.injOn]
    apply setIntegral_congr_fun md
    intro x hx
    have l := (e x (subset_closure hx)).fderiv_eq (𝕜:=ℝ)
    have r : 0 < (fderiv ℝ (R t) x).det := p _ (subset_closure hx)
    dsimp only
    rw [smul_eq_mul,abs_of_pos r]
    exact (pull_div a r k).2.symm.trans ((congrArg divOp l).symm)
  rw [i]
  exact ⟨fun _ => Y,fun _ => ⟨b,Subset.rfl⟩,tendsto_const_nhds,fun _ _ _ _ => tendsto_const_nhds⟩

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}

include u

theorem shell_gauss (a : Regular R) (p : Oriented R t (core v.S v.w \ core v.R v.z))
    (k : ContDiff ℝ 1 V) :
    (∫ y in R t '' (core v.S v.w \ core v.R v.z), fieldDiv V y) =
      movedFlux Ψ i (fluxPull (R t) V) - movedFlux Ψ o (fluxPull (R t) V) := by
  obtain ⟨Y,h⟩ := represent a p k (middle_side u).cp (middle_side u).md
  rw [← u.inner,← u.outer,← image_sdiff Ψ.injective] at h ⊢
  exact h.middle u.reg u.ref.oi u.ref.oo u.axis u.ref.dom.ci u.ref.dom.co u.ref.nest

theorem full_gauss (a : Regular R) (p : Oriented R t (core v.S v.w))
    (k : ContDiff ℝ 1 V) :
    (∫ y in R t '' core v.S v.w, fieldDiv V y) =
      -movedFlux Ψ o (fluxPull (R t) V) := by
  obtain ⟨Y,h⟩ := represent a p k v.dom.co v.dom.oo.measurableSet
  rw [← u.outer] at h ⊢
  exact h.inner u.reg u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
