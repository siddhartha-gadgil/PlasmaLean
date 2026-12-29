/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticTangent

/-! # The full outer pressure jet under ideal weak momentum -/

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


/-- Total pressure in magnetic units, evaluated at a moving outer label. -/
def surfaceLoad (_u : WallData v H μ p q b i o U J D W Ψ C)
    (Q : ℝ → Space ≃ₜ Space) (γ : ℝ) (z : Plane) :=
  let x := movedPoint Ψ o z
  load Q (μ*q) γ (v.G x) x

def normalStrain (Ψ : Space ≃ₜ Space) (o : CurvedFace) (Q : ℝ → Space ≃ₜ Space)
    (z : Plane) := ⟪grad Q (movedPoint Ψ o z) (movedNormal Ψ o z),movedNormal Ψ o z⟫

include u

theorem surface_load (h : 0 < Material.J Q t (movedPoint Ψ o z)) :
    surfaceLoad u Q γ z t = pressure v.G Q (μ*q) γ t (Q t (movedPoint Ψ o z)) := by
  rw [surfaceLoad,load,Adiabatic.formula,pull_pressure h]

theorem initial_frame (w : Solution v H W μ p q ρ σ γ m I) (j : 0 ∈ I)
    (hm : μ ≠ 0) (c : Cubic m.shell) (z : Plane) :
    HasDerivAt (fun t => Fdot m.shell t (movedPoint Ψ o z)) 0 0 :=
  c.flat (v.dom.oo.sdiff isClosed_closure) (start_acceleration u w j hm).2 (outer_closure u z)

theorem outer_jet (w : Solution v H W μ p q ρ σ γ m I) (j : 0 ∈ I)
    (hm : μ ≠ 0) (c : Cubic m.shell) (z : Plane) :
    let x := movedPoint Ψ o z
    Two (surfaceLoad u m.shell γ z) (‖v.G x‖^2/2+μ*q)
      (linear (μ*q) γ (v.G x) (grad m.shell x))
      (curvature (μ*q) γ (v.G x) (grad m.shell x)) :=
  pressure_jet w.motion.shell w.launch.2.1 (initial_frame u w j hm c z) _ _ _

theorem affine_plane (r : Regular Q)
    (e : EqOn (Material.velocity Q 0) (Outer.Affine.change a)
      (range (Forms.torusMap v.S v.w))) (z : Plane) :
    ScalarPlane (grad Q (movedPoint Ψ o z)) (movedNormal Ψ o z) a.1 ∧
      ⟪v.G (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
  rw [u.last]
  constructor
  · intro y h
    have l : ContDiff ℝ 1 (Material.velocity Q 0) :=
      (smooth_velocity r).comp (contDiff_const.prodMk contDiff_id)
    rw [grad,tangential_eq u l ((Outer.Affine.smooth a).of_le (by norm_num)) e z y h,
      affine_deriv]
    rfl
  apply u.reg.tangent_perp o (congrFun u.last) z
  rw [v.trace₃]
  exact v.tangent₃ z

/-- Specifying only the initial velocity on the sheet removes every
dependence on the transverse tangential shear at both orders. -/
theorem affine_jet (w : Solution v H W μ p q ρ σ γ m I) (j : 0 ∈ I)
    (hm : μ ≠ 0) (c : Cubic m.shell)
    (e : EqOn (Material.velocity m.shell 0) (Outer.Affine.change a)
      (range (Forms.torusMap v.S v.w))) (z : Plane) :
    let B := v.G (movedPoint Ψ o z)
    let h := normalStrain Ψ o m.shell z
    Two (surfaceLoad u m.shell γ z) (‖B‖^2/2+μ*q)
      (affineRate (μ*q) γ B a.1 h) (affineBend (μ*q) γ B a.1 h) := by
  obtain ⟨b,g⟩ := affine_plane u w.motion.shell e z
  have i := outer_jet u w j hm c z
  dsimp only at i
  rw [b.rate (u.reg.normal_unit _ _) g,b.bend (u.reg.normal_unit _ _) g] at i
  exact i

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
