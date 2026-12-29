/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallPull

/-! # Moving-interface pressure matching for all physical gap tests -/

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
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


include u

theorem Matching.full_work (s : Matching u Ω R Q γ d T t)
    (h : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (Q t) Y)
    (c : TestOn (Q t '' (W \ core v.S v.w)) Z) (w : EqOn Z 0 Wᶜ) :
    (∫ y in Q t '' (W \ core v.S v.w), first Z Y 0 y) =
      movedFlux Ψ o (fluxPull (Q t) ((-pressure v.G Q (μ*q) γ t) • Z)) := by
  have a := motion_on u s.collar (Icc t t)
  obtain ⟨P,k,l⟩ := pressure_cut s.collar.regular (a.shellPos t (left_mem_Icc.mpr le_rfl))
    (middle_side u) (μ*q) γ
  have r (V : Space → Space) :
      movedFlux Ψ o (fluxPull (Q t) ((-P) • V)) =
      movedFlux Ψ o (fluxPull (Q t) ((-pressure v.G Q (μ*q) γ t) • V)) := by
    apply pull_eq u.reg
    rw [u.last]
    rintro _ ⟨x,hx,rfl⟩
    have j := ((shell_face v.dom.oi v.dom.oo v.nested).subset ((Faces.last u).subset hx)).1
    rw [Pi.smul_apply',Pi.smul_apply',Pi.neg_apply,Pi.neg_apply,l (mem_image_of_mem _ j)]
  have b := vacuum_tests u (s.collar.chart t) h.flux.1 k.continuous
    (fun V a e => (s.work u h a e).trans (r V).symm)
  exact (b.virtual c w).trans (r Z)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
