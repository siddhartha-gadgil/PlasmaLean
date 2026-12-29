/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticMatchPath

/-! # A moving outer sheet satisfying the exact interface laws and initial bulk momentum -/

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

namespace Quadratic

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {B : ℝ → Plane → Space} {S : ℝ → Space ≃ₜ Space} {Y₀ : ℝ → Space → Space}


/-- The uncorrected straight path Q supplies the launch. The corrected
path S has the same velocity and acceleration at zero. The field and
pressure conditions hold on the entire short interval. -/
structure Prepared (u : WallData v H μ p q b i o U J D W Ψ C) (Ω : Set Space) (γ : ℝ)
    (R Q S : ℝ → Space ≃ₜ Space) (P d : ℝ → Plane → ℝ) : Prop where
  straight : Ballistic u Ω γ R Q P
  collar : CollarMotion (shellCollar u Ω) W S
  density : DensityPath u R γ d
  correction : Correction Ψ o Q S (repair Ψ o Q d)
  matching : ∀ᶠ t in 𝓝 (0:ℝ), Matching u Ω R S γ d (relativeColumn Ψ o R S) t

include u

theorem prepare (m : 0 < μ*q) (g : 0 < γ)
    (a : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω) :
    ∃ R Q S P d, Prepared u Ω γ R Q S P d := by
  obtain ⟨R,Q,P,h⟩ := ballistic u m g a b
  obtain ⟨S,d,l,r,i,k⟩ := h.correct u m g a b
  exact ⟨R,Q,S,P,d,h,l,r,i,k⟩

namespace Prepared

variable (h : Prepared u Ω γ R Q S P d)
include h

theorem start : Material.acceleration S 0 = 0 :=
  h.correction.force.trans h.straight.linearShell.zero

theorem normal : ⟪Material.velocity S 0 (movedPoint Ψ o 0),movedNormal Ψ o 0⟫ = 1 := by
  rw [h.correction.launch,h.straight.common]
  exact h.straight.swing.choose_spec.1

theorem initial_balance (σ : ℝ) :
    PiolaBalance (OpenShell v) v.G S μ q σ γ 0 := by
  have k := shell_necessary u (Rest.motion v W univ) (mem_univ (0:ℝ))
    (Rest.momentum u 1 σ γ 0)
  intro X x y z
  have r : piolaWork v.G S μ q σ γ 0 X = piolaWork v.G rest.shell μ q σ γ 0 X := by
    ext1 w
    rw [piolaWork,piolaWork,h.start u]
    simp [piolaAt,stressAt,Material.F,h.collar.initial,rest,Material.acceleration,
      Material.velocity]
  rw [r]
  exact k X x y z

theorem launch_equations (ρ σ : ℝ) : Equations v H W μ p q ρ σ γ (moving S) 0 :=
  (h.matching.self_of_nhds.equations u ρ σ).mpr (h.initial_balance u σ)

theorem changes :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), S t (movedPoint Ψ o 0) ∉ frontier (core v.S v.w) ∧
      S t '' frontier (core v.S v.w) ≠ frontier (core v.S v.w) ∧
      S t '' core v.S v.w ≠ core v.S v.w :=
  exits u h.collar.regular h.collar.initial (h.normal u)

theorem pressure (g : 0 < γ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, surfaceLoad u S γ z t = P t z := by
  have k := h.straight.corrected_jacobian u h.correction
  filter_upwards [k,h.straight.law u g h.density,
    h.correction.frame] with t r l f z
  have v₀ : ⟪v.G (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
    rw [u.last]
    apply u.reg.tangent_perp o (congrFun u.last) z
    rw [v.trace₃]
    exact v.tangent₃ z
  rw [← l z,surfaceLoad,load,boundaryLaw,frameFlux,(f z).2,adjust_agrees _ _ _ _ v₀]
  exact congrArg _ (congrFun r z)

end Prepared

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
