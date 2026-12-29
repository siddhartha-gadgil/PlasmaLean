/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchThirdPoint

/-! # Tangential equations at the moving outer torus -/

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

namespace Third

open Quadratic


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {S T : ℝ → Space ≃ₜ Space} {L₀ : Set (Space → Space)} {τ δ₀ : ℝ}
variable {B : Space → Space} {c e : Space}


include u

theorem tangent_angle (z : Plane) :
    ∃ b : Plane, fderiv ℝ (movedPoint Ψ o) z b = v.G (movedPoint Ψ o z) := by
  rw [u.last,v.trace₃]
  exact v.tangent₃ z

/-- The fixed direction of the reference field in material angles. -/
def angle (u : WallData v H μ p q b i o U J D W Ψ C) (z : Plane) : Plane :=
  (tangent_angle u z).choose

theorem angle_spec (z : Plane) :
    fderiv ℝ (movedPoint Ψ o) z (angle u z) = v.G (movedPoint Ψ o z) :=
  (tangent_angle u z).choose_spec

theorem ribbon (a : Regular Q) (z : Plane) (e : Plane) :
    fderiv ℝ (Q t ∘ movedPoint Ψ o) z e =
      Material.F Q t (movedPoint Ψ o z) (fderiv ℝ (movedPoint Ψ o) z e) := by
  have c : ContDiff ℝ 2 (Q t) := a.comp (contDiff_const.prodMk contDiff_id)
  rw [fderiv_comp z (c.differentiable (by norm_num) _)
    ((u.reg.point_smooth o).differentiable (by norm_num) z)]
  rfl

theorem field_frame (a : Regular Q) (t : ℝ) (z : Plane) :
    fderiv ℝ (Q t ∘ movedPoint Ψ o) z (angle u z) = frameFlux u Q t z := by
  rw [ribbon u a,angle_spec u,frameFlux]

/-- The tangential projection involves only surface data, even if
the shell boundary has nonzero acceleration. -/
theorem angular (a : Regular Q) (j : Oriented Q t (OpenShell v))
    (r : PiolaBalance (OpenShell v) v.G Q μ q σ γ t) (z e : Plane) :
    μ*σ*⟪fderiv ℝ (Q t ∘ movedPoint Ψ o) z e,acceleration Q t (movedPoint Ψ o z)⟫ =
      ⟪fderiv ℝ (fun y => materialDensity Ψ o Q t y • frameFlux u Q t y) z (angle u z),
        fderiv ℝ (Q t ∘ movedPoint Ψ o) z e⟫ -
          (materialDensity Ψ o Q t z)⁻¹ *
            fderiv ℝ (fun y => Quadratic.surfaceLoad u Q γ y t) z e := by
  have p (z : Plane) := j _ (outer_closure u z)
  have g := Galerkin.side u
  obtain ⟨O,i,m,k⟩ := g.ext
  have l := outer_closure u z
  have c := k.contDiffAt (i.mem_nhds (m l))
  obtain ⟨f,h⟩ := regular a (p z) c μ q γ
  have d₀ := (u.reg.point_smooth o).differentiable (by norm_num) z
  have b : (fun y => materialDensity Ψ o Q t y • frameFlux u Q t y) =
      frozen v.G Q t ∘ movedPoint Ψ o := rfl
  have w : (fun y => Quadratic.surfaceLoad u Q γ y t) =
      pressure v.G Q μ q γ t ∘ movedPoint Ψ o := by
    funext y
    rw [Quadratic.surfaceLoad,Quadratic.load,Adiabatic.formula,Function.comp_apply,pressure,frozen,
      Real.inv_rpow (p y).le,Real.rpow_neg (p y).le]
  rw [b,w,fderiv_comp z (f.differentiableAt one_ne_zero) d₀,
    fderiv_comp z (h.differentiableAt one_ne_zero) d₀,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,angle_spec u,ribbon u a,materialDensity,inv_inv]
  exact material (v.dom.oo.sdiff isClosed_closure) g a j r _ l _

end Third

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
