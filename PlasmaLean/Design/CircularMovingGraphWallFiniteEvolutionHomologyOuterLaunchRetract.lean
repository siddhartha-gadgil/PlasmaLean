/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchProject

/-! # Smooth tubular projection and its derivative on tangent vectors -/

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


structure Retract (S : Set Space) (P : Space → Space) : Prop where
  smooth : ContDiff ℝ 2 P
  returns : EqOn P id S
  near : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, P y ∈ S

variable {P : Space → Space}

theorem Retract.cut {S : Set Space} (a : Retract S P) (b : IsCompact S) :
    ∃ χ : Space → ℝ, ContDiff ℝ 2 χ ∧ EqOn χ 1 S ∧ MapsTo P (tsupport χ) S := by
  have s : S ⊆ interior (P ⁻¹' S) :=
    fun _ hx => mem_interior_iff_mem_nhds.mpr (a.near _ hx)
  obtain ⟨χ,d,_,l,e⟩ := Drift.cutoff_exists b isOpen_interior s
  exact ⟨χ,d.of_le (by norm_num),fun _ hx => (e _ hx).self_of_nhds,l.trans interior_subset⟩

include u

theorem retract : ∃ P, Retract (range (Forms.torusMap v.S v.w)) P := by
  obtain ⟨Q,n,r,l⟩ := projection o
  let B := Ψ ∘ Q ∘ Ψ.symm
  let S := range (Forms.torusMap v.S v.w)
  let U := {x | ContDiffAt ℝ 2 B x}
  have i : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 2 B x from hx).eventually (by norm_num)
  have e (x : Space) (hx : x ∈ S) : Ψ.symm x ∈ range o.toTestFace.map := by
    rw [show S = range (movedPoint Ψ o) from congrArg range u.last.symm] at hx
    obtain ⟨y,rfl⟩ := hx
    exact ⟨y,(Ψ.symm_apply_apply _).symm⟩
  have s : S ⊆ U := fun x hx =>
    (u.reg.smooth.of_le (by norm_num : (2:ℕ∞ω) ≤ 15)).contDiffAt.comp x
      ((l _ (e _ hx)).comp _ (u.reg.backward.of_le (by norm_num)).contDiffAt)
  have f : ContDiffOn ℝ 2 B U :=
    fun x hx => (show ContDiffAt ℝ 2 B x from hx).contDiffWithinAt
  obtain ⟨P,k,_,h⟩ := cut_regular v.dom.outer.periodicTorus.isCompact_range_torusMap
    i s (by norm_num) f
  refine ⟨P,k,?_,?_⟩
  · intro x hx
    rw [(h _ hx).self_of_nhds]
    exact (congrArg Ψ (r (e _ hx))).trans (Ψ.apply_symm_apply _)
  intro x hx
  filter_upwards [h _ hx] with y g
  rw [g,← u.last]
  obtain ⟨a,d⟩ := n (mem_univ (Ψ.symm y))
  exact ⟨a,congrArg Ψ d⟩

theorem tangent (a : Retract (range (Forms.torusMap v.S v.w)) P) {y : Plane} {z : Space}
    (h : ⟪z,movedNormal Ψ o y⟫ = 0) :
    fderiv ℝ P (Forms.torusMap v.S v.w y) z = z := by
  obtain ⟨w,b⟩ := tangent_of_normal_zero (v.dom.outer.immersion y) (u.reg.normal_unit o y)
    (fun z => u.reg.tangent_perp o (congrFun u.last) y ⟨z,rfl⟩) h
  have i := v.dom.outer.contDiff_torusMap.differentiable (by norm_num) y
  have c := fderiv_comp y (a.smooth.differentiable (by norm_num) _) i
  rw [show P ∘ Forms.torusMap v.S v.w = Forms.torusMap v.S v.w from
    funext fun _ => a.returns (mem_range_self _)] at c
  rw [← b]
  exact congrArg (fun L : Plane →L[ℝ] Space => L w) c.symm

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
