/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticDirection

/-! # A ballistic collar matching both vacuum pressure derivatives -/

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


/-- An actual straight path of the plasma labels, with the same outer
trace as a smooth vacuum clock. Pressure is matched through second order.
No assertion about momentum at positive times is included. -/
structure Ballistic (u : WallData v H μ p q b i o U J D W Ψ C) (Ω : Set Space) (γ : ℝ)
    (R Q : ℝ → Space ≃ₜ Space) (P : ℝ → Plane → ℝ) : Prop where
  given : SmoothClock W R
  linearClock : Straight R (Material.velocity R 0)
  collar : CollarMotion (shellCollar u Ω) W Q
  linearShell : Straight Q (Material.velocity Q 0)
  traction : VacuumLaw u R P
  common : ∀ z, Material.velocity Q 0 (movedPoint Ψ o z) =
    Material.velocity R 0 (movedPoint Ψ o z)
  swing : ∃ e, Swings Ψ o (Material.velocity R 0) e
  spatial : ContDiff ℝ 3 (grad Q ∘ movedPoint Ψ o)
  pressure : ∀ z, Fits u γ P z (grad Q (movedPoint Ψ o z))

include u

theorem ballistic (m : 0 < μ*q) (g : 0 < γ)
    (a : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω) :
    ∃ R Q P, Ballistic u Ω γ R Q P := by
  obtain ⟨R,X,e,l,n,c,_,_,f⟩ := swing_clock u a b
  obtain ⟨P,h⟩ := vacuum_law u l m
  obtain ⟨B,r,j,t⟩ := choose_column u h l c f m g
  obtain ⟨V,d,k,w,i⟩ := realize_column u c r j a b
  let A := fun t : ℝ => t • V
  have s : ContDiff ℝ 3 (Function.uncurry A) := contDiff_fst.smul (d.comp contDiff_snd)
  obtain ⟨Q,q,y⟩ := chart_path k (fun _ h => (w h).1.2) w s (zero_smul ℝ _)
    (fun t => tsupport_smul_subset_right (fun _ => t) V)
  have z : Straight Q V := y
  refine ⟨R,Q,P,l,by rw [n.velocity]; exact n,q,by rw [z.velocity]; exact z,h,?_,?_,?_,?_⟩
  · rw [z.velocity,n.velocity]
    exact fun x => (i x).1
  · rw [n.velocity]
    exact ⟨e,f⟩
  · have a : ContDiff ℝ 3 (fderiv ℝ X ∘ movedPoint Ψ o) :=
      (c.fderiv_right (by norm_num)).comp ((u.reg.point_smooth o).of_le (by norm_num))
    have g := smooth_adjust a ((u.reg.normal_smooth o).of_le (by norm_num)) r
    unfold grad
    rw [z.velocity]
    convert g using 1
    exact funext fun y => (i y).2
  intro x
  rw [grad,z.velocity,(i x).2]
  exact t x

theorem Ballistic.trace (a : Ballistic u Ω γ R Q P) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, Q t (movedPoint Ψ o z) = R t (movedPoint Ψ o z) := by
  filter_upwards [a.linearClock,a.linearShell] with t i j z
  rw [i,j,a.common]

theorem Ballistic.exits (a : Ballistic u Ω γ R Q P) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Q t (movedPoint Ψ o 0) ∉ frontier (core v.S v.w) ∧
      Q t '' frontier (core v.S v.w) ≠ frontier (core v.S v.w) ∧
      Q t '' core v.S v.w ≠ core v.S v.w := by
  apply Quadratic.exits u a.collar.regular a.collar.initial
  rw [a.common]
  exact a.swing.choose_spec.1

theorem Ballistic.pressure_jet (a : Ballistic u Ω γ R Q P) (z : Plane) :
    Two (surfaceLoad u Q γ z) (P 0 z) (firstRate P z) (secondRate P z) := by
  let x := movedPoint Ψ o z
  have h : Cubic Q := a.collar.reg
  have d : HasDerivAt (fun t => Fdot Q t x) 0 0 := by
    simpa [a.linearShell.zero] using h.mixed x
  have e := Quadratic.pressure_jet h.regular a.collar.initial d (μ*q) γ (v.G x)
  have v := a.pressure z
  rw [firstRate,secondRate,v.slope,v.twice.deriv,v.value]
  exact e

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
