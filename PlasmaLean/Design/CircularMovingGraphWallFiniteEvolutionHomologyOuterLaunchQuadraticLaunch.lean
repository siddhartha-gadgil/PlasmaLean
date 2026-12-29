/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticSwing

/-! # Realizing a localized magnetic launch with chosen transverse derivative -/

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


include u

/-- A concrete point exits the old sheet on both sides of launch. -/
theorem exits (c : Regular Q) (j : Q 0 = Homeomorph.refl _)
    (f : ⟪Material.velocity Q 0 (movedPoint Ψ o 0),movedNormal Ψ o 0⟫ = 1) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), Q t (movedPoint Ψ o 0) ∉ frontier (core v.S v.w) ∧
      Q t '' frontier (core v.S v.w) ≠ frontier (core v.S v.w) ∧
      Q t '' core v.S v.w ≠ core v.S v.w := by
  obtain ⟨φ,d⟩ := defining u
  let x := movedPoint Ψ o 0
  have p : ContDiff ℝ 2 (fun t => Q t x) := c.comp (contDiff_id.prodMk contDiff_const)
  have h : HasDerivAt (fun t => φ (Q t x)) 1 0 := by
    have e := (d.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt
      (0:ℝ) (p.differentiable (by norm_num) 0).hasDerivAt
    have k : Q 0 x = x := by rw [j]; rfl
    rw [k] at e
    exact e.congr_deriv ((d.rate _ _).trans f)
  filter_upwards [h.eventually_ne (c:=0) one_ne_zero] with t i
  have q : Q t x ∉ frontier (core v.S v.w) := by
    rw [← Faces.last u,← u.last]
    rintro ⟨z,r⟩
    exact i ((congrArg φ r.symm).trans (d.zero z))
  have l : Q t '' frontier (core v.S v.w) ≠ frontier (core v.S v.w) := by
    intro b
    apply q
    apply b.subset
    exact mem_image_of_mem (Q t) (by rw [← Faces.last u,← u.last]; exact mem_range_self _)
  exact ⟨q,l,fun e => l (by rw [(Q t).image_frontier,e])⟩

theorem realize_column (c : ContDiff ℝ 14 X)
    {B : Plane → Space} (b : ContDiff ℝ 3 B) (d : Single o B)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) :
    ∃ V, ContDiff ℝ 3 V ∧ HasCompactSupport V ∧ tsupport V ⊆ shellCollar u Ω ∧
      ∀ y, V (movedPoint Ψ o y) = X (movedPoint Ψ o y) ∧
        fderiv ℝ V (movedPoint Ψ o y) =
          adjust (fderiv ℝ X (movedPoint Ψ o y)) (movedNormal Ψ o y) (B y) := by
  obtain ⟨S,l,_,_,j⟩ := u.reg.defining o isClosed_empty (empty_disjoint _)
  obtain ⟨D,χ,f,g,k⟩ := local_cut u a h
  obtain ⟨Y,v,_,_,r⟩ := u.reg.trace o (n:=3) (by norm_num) b d isClosed_empty (empty_disjoint _)
  have n : ContDiff ℝ 3 (S • Y) := (l.of_le (by norm_num)).smul v
  let A := X + S • Y
  refine ⟨χ • A,(k.smooth.of_le (by norm_num)).smul ((c.of_le (by norm_num)).add n),
    k.compact.smul_right,(tsupport_smul_subset_left _ _).trans k.shell,?_⟩
  intro z
  let x := movedPoint Ψ o z
  have p : x ∈ D := g (by rw [← Faces.last u,← u.last]; exact mem_range_self _)
  have e : χ • A =ᶠ[𝓝 x] A := by
    filter_upwards [f.mem_nhds p] with w hw
    rw [Pi.smul_apply',k.core (subset_closure hw),Pi.one_apply,one_smul]
  refine ⟨?_,?_⟩
  · change (χ • A) x = X x
    rw [e.self_of_nhds]
    simp [A,x,(j z).1]
  change fderiv ℝ (χ • A) x = _
  rw [e.fderiv_eq]
  unfold A x
  rw [fderiv_add (c.differentiable (by norm_num) _) (n.differentiable (by norm_num) _),
    fderiv_smul (l.differentiable (by norm_num) _) (v.differentiable (by norm_num) _),
    (j z).1,zero_smul,zero_add,r,adjust]
  congr 1
  ext1 y
  rw [ContinuousLinearMap.smulRight_apply,InnerProductSpace.rankOne_apply,
    ← inner_gradient_left,(j z).2]

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
