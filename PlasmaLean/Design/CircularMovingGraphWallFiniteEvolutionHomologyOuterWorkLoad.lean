/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterBoundary

/-! # Pressure work with the actual transverse stretch -/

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

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


/-- The reference normal in this convention points into the plasma. -/
def areaRate (Ψ : Space ≃ₜ Space) (o : CurvedFace) (X : Space → Space) (y : Plane) :=
  movedArea Ψ o y * ⟪X (movedPoint Ψ o y),movedNormal Ψ o y⟫

def tractionLoad (Ψ : Space ≃ₜ Space) (o : CurvedFace) (B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (t r p γ : ℝ) (y : Plane) :=
  let x := movedPoint Ψ o y
  load r (Material.J P t x) (B x) p γ

def power (Ψ : Space ≃ₜ Space) (o : CurvedFace) (B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (t r p γ : ℝ) (X : Space → Space) :=
  ∫ y, -tractionLoad Ψ o B P t r p γ y * areaRate Ψ o X y ∂cellMeasure

def mismatch (Ψ : Space ≃ₜ Space) (o : CurvedFace) (B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (t r p γ : ℝ) (y : Plane) :=
  load r (r^3) (B (movedPoint Ψ o y)) p γ - tractionLoad Ψ o B P t r p γ y

def transfer (Ψ : Space ≃ₜ Space) (o : CurvedFace) (B : Space → Space)
    (P : ℝ → Space ≃ₜ Space) (t r p γ : ℝ) (X : Space → Space) :=
  ∫ y, mismatch Ψ o B P t r p γ y * areaRate Ψ o X y ∂cellMeasure

theorem flux_rate (a : RegularMove Ψ) (o : CurvedFace) (X : Space → Space) :
    movedFlux Ψ o X = ∫ y, areaRate Ψ o X y ∂cellMeasure := by
  unfold movedFlux
  exact integral_congr_ae (ae_of_all _ (a.flux_eq o X))

include u

theorem area_int (c : ContDiff ℝ 1 X) :
    Integrable (areaRate Ψ o X) cellMeasure := by
  have d : Continuous (movedPoint Ψ o) := u.last.symm ▸ v.dom.outer.contDiff_torusMap.continuous
  exact cell_integrable ((u.reg.area_smooth o).continuous.mul
    ((c.continuous.comp d).inner (u.reg.normal_smooth o).continuous))

theorem force_flux (a : MotionOn v W m I) (ht : t ∈ I)
    (h : EqOn (m.shell t) (move d) (range (Forms.torusMap v.S v.w)))
    (γ : ℝ) (X : Space → Space) :
    movedFlux Ψ o (surfaceVector v.G m.shell μ q γ t X) =
      power Ψ o v.G m.shell t (1+d.1) (μ*q) γ X := by
  rw [flux_rate u.reg,power]
  apply integral_congr_ae
  filter_upwards with y
  rw [areaRate,areaRate,surfaceVector,ContinuousLinearMap.adjoint_inner_left,
    tractionLoad,u.last,traction u a ht h,real_inner_smul_right]
  ring

theorem boundary_power (a : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y)
    (h : EqOn (m.shell t) (move d) (range (Forms.torusMap v.S v.w)))
    (c : ContDiff ℝ 1 X) (g : ContDiff ℝ 1 Z) (f : EqOn Z 0 Wᶜ)
    (e : EqOn X (Z ∘ m.shell t) (range (Forms.torusMap v.S v.w))) :
    (∫ y in m.gap t '' (W \ core v.S v.w), first Z Y 0 y) =
      power Ψ o v.G m.shell t (1+d.1) (μ*q) γ X := by
  rw [shell_work u a ht w c g f e,force_flux u a ht h]

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
