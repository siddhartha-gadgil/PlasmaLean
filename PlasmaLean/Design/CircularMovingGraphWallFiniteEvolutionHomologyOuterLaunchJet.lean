/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchDepth

/-! # Prescribing the entire transverse velocity derivative at a moving sheet -/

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


theorem normal_pair (a : RegularMove Ψ) (o : CurvedFace) (y : Plane) :
    ⟪fderiv ℝ Ψ (o.toTestFace.map y) (o.N y),movedNormal Ψ o y⟫ =
      ‖conormal Ψ o y‖⁻¹ := by
  rw [movedNormal,real_inner_smul_right]
  conv_lhs =>
    rhs
    rw [conormal,ContinuousLinearMap.adjoint_inner_right,(a.invert _).inverse_apply_self,
      real_inner_self_eq_norm_sq,o.unit,one_pow]
  rw [mul_one]

include u

theorem normal_slope (B : Plane → Space) (b : ContDiff ℝ 2 B)
    (s : ∀ y z, o.toTestFace.map y = o.toTestFace.map z → B y = B z) :
    ∃ P : Space → Space, ContDiff ℝ 2 P ∧ HasCompactSupport P ∧
      EqOn P 0 (range (Forms.torusMap v.S v.w)) ∧
      ∀ y z, fderiv ℝ P (movedPoint Ψ o y) z = ⟪z,movedNormal Ψ o y⟫ • B y := by
  let C := fun y => ‖conormal Ψ o y‖⁻¹ • B y
  have j : ContDiff ℝ 2 C :=
    (((u.reg.conormal_smooth o).of_le (show (2:ℕ∞ω) ≤ 9 by norm_num)).norm ℝ
      (u.reg.conormal_ne o) |>.inv fun _ => norm_ne_zero_iff.mpr (u.reg.conormal_ne o _)).smul b
  have g (y z) (e : o.toTestFace.map y = o.toTestFace.map z) : C y = C z := by
    dsimp only [C]
    rw [conormal_descends Ψ o _ _ e,s _ _ e]
  obtain ⟨P,k,r,h,d⟩ := moved_slope u C j g
  refine ⟨P,k,r,h,?_⟩
  intro y z
  let w := fderiv ℝ Ψ (o.toTestFace.map y) (o.N y)
  let t := ⟪z,movedNormal Ψ o y⟫ * ‖conormal Ψ o y‖
  have e : t * ‖conormal Ψ o y‖⁻¹ = ⟪z,movedNormal Ψ o y⟫ :=
    mul_inv_cancel_right₀ (norm_ne_zero_iff.mpr (u.reg.conormal_ne o y)) _
  have f : ⟪z-t • w,movedNormal Ψ o y⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,normal_pair u.reg o y,e,sub_self]
  have l := tangential_eq u (k.of_le (by norm_num)) contDiff_const h y _ f
  rw [← u.last,map_sub,map_smul,d] at l
  change fderiv ℝ P (movedPoint Ψ o y) z - t • (‖conormal Ψ o y‖⁻¹ • B y) = _ at l
  simpa [smul_smul,e,sub_eq_zero] using l

/-- The full normal derivative of a smooth launch can be altered by an
arbitrary smooth vector field on the torus while retaining its trace.
The alteration is supported in a prescribed neighborhood. -/
theorem realize_jet (c : ContDiff ℝ 2 X)
    (B : Plane → Space) (b : ContDiff ℝ 2 B)
    (s : ∀ y z, o.toTestFace.map y = o.toTestFace.map z → B y = B z)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) :
    ∃ V, ContDiff ℝ 2 V ∧ HasCompactSupport V ∧
      tsupport V ⊆ Ω ∩ W ∩ (closure (core v.R v.z))ᶜ ∧
      EqOn V X (range (Forms.torusMap v.S v.w)) ∧
      ∀ y z, fderiv ℝ V (movedPoint Ψ o y) z = fderiv ℝ X (movedPoint Ψ o y) z +
        ⟪z,movedNormal Ψ o y⟫ • B y := by
  obtain ⟨P,k,_,j,d⟩ := normal_slope u B b s
  obtain ⟨D,φ,g,e,m⟩ := local_cut u a h
  let V := φ • (X+P)
  have eq (x) (hx : x ∈ range (Forms.torusMap v.S v.w)) : V =ᶠ[𝓝 x] X + P := by
    filter_upwards [g.mem_nhds (e ((Faces.last u).subset hx))] with y hy
    simp only [V,Pi.smul_apply',m.core (subset_closure hy),Pi.one_apply,one_smul]
  refine ⟨V,(m.smooth.of_le (by norm_num)).smul (c.add k),m.compact.smul_right,
    (tsupport_smul_subset_left _ _).trans m.shell,?_,?_⟩
  · intro x hx
    rw [(eq _ hx).self_of_nhds,Pi.add_apply,j hx,Pi.zero_apply,add_zero]
  intro y z
  have l := eq (movedPoint Ψ o y) (by rw [u.last]; exact mem_range_self _)
  rw [l.fderiv_eq,fderiv_add (c.differentiable (by norm_num) _)
    (k.differentiable (by norm_num) _),← d]
  rfl

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
