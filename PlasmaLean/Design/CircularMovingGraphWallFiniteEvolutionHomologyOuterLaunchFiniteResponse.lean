/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFinitePressure
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAdiabaticRegular

/-! # Unique nonlinear boundary density along a finite interface path -/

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


def frameFlux (_u : WallData v H μ p q b i o U J D W Ψ C) (R : ℝ → Space ≃ₜ Space)
    (t : ℝ) (z : Plane) :=
  Material.F R t (movedPoint Ψ o z) (v.G (movedPoint Ψ o z))

/-- The inverse material Jacobian is the normalized density. -/
def boundaryLaw (u : WallData v H μ p q b i o U J D W Ψ C) (R : ℝ → Space ≃ₜ Space)
    (γ t : ℝ) (d : Plane → ℝ) (z : Plane) :=
  Adiabatic.pressure (μ*q) γ (frameFlux u R t z) (d z)

def Response (u : WallData v H μ p q b i o U J D W Ψ C) (R : ℝ → Space ≃ₜ Space)
    (γ t : ℝ) (d : Plane → ℝ) :=
  FaceRegular o 0 d ∧ (∀ z, 0 < d z) ∧
    FiniteDensity u (R t) (signedLoad Ψ o R t (boundaryLaw u R γ t d))

include u

theorem frame_flux (a : SmoothClock W R) :
    ContDiff ℝ 3 (Function.uncurry (frameFlux u R)) :=
  ((a.frame.of_le (by norm_num)).comp (contDiff_fst.prodMk
    (((u.reg.point_smooth o).of_le (by norm_num)).comp contDiff_snd))).clm_apply
    (((field_five u).of_le (by norm_num)).comp contDiff_snd)

theorem frame_single (R : ℝ → Space ≃ₜ Space) (t : ℝ) :
    Single o (frameFlux u R t) := by
  intro y z e
  simp only [frameFlux,movedPoint,e]

theorem adiabatic_response (a : SmoothClock W R) (p₀ : 0 < μ*q) (g : 0 < γ) :
    ∃ d : ℝ → Plane → ℝ, d 0 = 1 ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      (∀ z, ContDiffAt ℝ 3 (Function.uncurry d) (t,z)) ∧ Response u R γ t (d t) := by
  obtain ⟨P,j,s⟩ := pressure_path u a p₀
  let d := fun t z => Adiabatic.root (μ*q) γ (frameFlux u R t z,P t z)
  refine ⟨d,?_,?_⟩
  · funext z
    simpa [d,j,frameFlux,first_F a.initial] using
      Adiabatic.initial p₀ g (v.G (movedPoint Ψ o z))
  filter_upwards [s] with t h
  have c (z) : ContDiffAt ℝ 3 (Function.uncurry d) (t,z) := by
    have v₀ : ContDiffAt ℝ ∞ (Adiabatic.root (μ*q) γ) (frameFlux u R t z,P t z) :=
      Adiabatic.regular p₀ g (h.2.2.1 z)
    have v₁ : ContDiffAt ℝ 3 (Adiabatic.root (μ*q) γ) (frameFlux u R t z,P t z) :=
      v₀.of_le (by simp)
    exact v₁.comp (t,z) ((frame_flux u a).contDiffAt.prodMk (h.1 z))
  have k (z) := Adiabatic.solve p₀ g (z:=(frameFlux u R t z,P t z)) (h.2.2.1 z)
  refine ⟨c,⟨?_,?_⟩,fun z => (k z).1,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    exact ((c z).of_le (by simp : (0:ℕ∞ω) ≤ 3)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  · intro y z e
    simp only [d,frame_single u R t _ _ e,h.2.1.2 _ _ e]
  have i : boundaryLaw u R γ t (d t) = P t := funext fun z => (k z).2
  rw [i]
  exact h.2.2.2

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
