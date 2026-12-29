/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFlux

/-! # Cancelling the static stress against every instantaneous test velocity -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem div_int (k : IsCompact (closure D)) (c : ContDiff ℝ 1 X) :
    IntegrableOn (fieldDiv X) D := by
  have e : Continuous (fieldDiv X) := by
    unfold fieldDiv
    simp_rw [← trace_eq_div]
    exact (TauCeti.traceCLM ℝ Space).continuous.comp (c.continuous_fderiv one_ne_zero)
  exact (e.continuousOn.integrableOn_compact k).mono_set subset_closure

theorem shift {B : Space → Space} (a : Side D B) (c : ContDiff ℝ 1 X)
    (p q : ℝ) :
    (∫ x in D, first X B (p-q) x) =
      (∫ x in D, first X B p x) + q * ∫ x in D, fieldDiv X x := by
  have b := first_integrable a.cp a.md (side_mem a) (continuousOn_const (c:=p))
    (fun _ _ => c.contDiffAt)
  rw [← integral_const_mul,← integral_add b ((div_int a.cp c).const_mul _)]
  apply setIntegral_congr_fun a.md
  intro x _
  simp only [first,total]
  ring

include u

theorem static (l : m.shell 0 = Homeomorph.refl _) (z : R 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 1 X) (f : EqOn X 0 Wᶜ) (γ : ℝ) :
    (∫ x in core v.R v.z, first X v.F (μ*(p-q)) x) +
    (∫ x in core v.S v.w \ core v.R v.z, first X v.G (μ*0) x) +
      sheet Ψ o (loadMap v.G m.shell R (μ*q) γ 0) X = 0 := by
  have k := u.reg.gauss o u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co c
  rw [u.outer] at k
  have i := Outer.Affine.reference u c f γ 0
  rw [mul_sub,show μ*0 = μ*q-μ*q by ring,shift (inner_side v) c,shift (middle_side u) c,
    setIntegral_sdiff (inner_side v).md (div_int v.dom.co c) (subset_closure.trans v.nested),
    first_flux u l z c γ]
  linarith only [i,congrArg (μ*q * ·) k]

def work (Ψ : Space ≃ₜ Space) (o : CurvedFace) (v : TraceVacuum l j A M G F)
    (m : Paths) (R : ℝ → Space ≃ₜ Space) (μ p q γ t : ℝ) :=
  bulk (core v.R v.z) v.F R μ (p-q) t +
  bulk (core v.S v.w \ core v.R v.z) v.G R μ 0 t +
  normalWork Ψ o v.G m.shell R (μ*q) γ t

theorem work_cont (w : Solution v H W μ p q ρ σ γ m I)
    (a : Extension (core v.S v.w) W m.shell V R) :
    ContinuousAt (work Ψ o v m R μ p q γ) 0 :=
  ((bulk_cont (inner_side v) a.regular (a.oriented 0 _) μ (p-q)).add
    (bulk_cont (middle_side u) a.regular (a.oriented 0 _) μ 0)).add
      (normal_cont u w.motion w.launch a γ)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
