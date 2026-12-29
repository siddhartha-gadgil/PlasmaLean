/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStrain
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchSmall

/-! # Independent normal derivatives in a smooth tubular neighborhood -/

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


/-- Extend a transverse velocity gradient from the fixed torus in normal
coordinates. Only its values on the torus must be single-valued. -/
theorem tube_slope (o : CurvedFace) (B : Plane → Space) (b : ContDiff ℝ 2 B)
    (s : ∀ y z, o.toTestFace.map y = o.toTestFace.map z → B y = B z) :
    ∃ P : Space → Space,
      (∀ y, ContDiffAt ℝ 2 P (o.toTestFace.map y)) ∧
      ∀ y, ∀ᶠ t : ℝ in 𝓝 0, P (o.toTestFace.map y + t • o.N y) = t • B y := by
  classical
  obtain ⟨δ,p,sep⟩ := o.separated
  let D (x : Space) := ∃ z : BoxPoint, |z.1| < δ ∧ o.tube z = x
  let P := fun x => if h : D x then (-h.choose.1) • B h.choose.2 else 0
  have e (z : BoxPoint) (k : |z.1| < δ) : P (o.tube z) = (-z.1) • B z.2 := by
    have h : D (o.tube z) := ⟨z,k,rfl⟩
    rw [show P (o.tube z) = _ from dite_eq_left h]
    obtain ⟨a,ha,b,c⟩ := equivalent o h.choose.2
    obtain ⟨a',ha',b',c'⟩ := equivalent o z.2
    obtain ⟨i,j⟩ := sep _ _ h.choose_spec.1 k a ha a' ha' ((c _).trans
      (h.choose_spec.2.trans (c' _).symm))
    rw [i,s _ _ (b.symm.trans (j.trans b'))]
  refine ⟨P,?_,?_⟩
  · intro q
    obtain ⟨T,d,l,r,_⟩ := o.tube_inverse q
    have a : T (o.toTestFace.map q) = (0,q) := by
      simpa [CurvedFace.tube,CurvedFace.ray] using l.self_of_nhds
    have c : ContDiffAt ℝ 2 (fun x => (-(T x).1) • B (T x).2) (o.toTestFace.map q) :=
      d.contDiffAt.fst.neg.smul (b.contDiffAt.comp _ d.contDiffAt.snd)
    refine c.congr_of_eventuallyEq ?_
    filter_upwards [r,d.continuousAt.fst.abs.eventually (gt_mem_nhds
      (show |(T (o.toTestFace.map q)).1| < δ by simpa [a] using p))] with y g h
    exact (congrArg P g).symm.trans (e _ h)
  intro y
  filter_upwards [continuous_id.abs.continuousAt.eventually (gt_mem_nhds
    (show |id (0:ℝ)| < δ by simpa using p))] with t ht
  simpa [CurvedFace.tube,CurvedFace.ray] using e (-t,y) (by simpa using ht)

include u

theorem moved_slope (B : Plane → Space) (b : ContDiff ℝ 2 B)
    (s : ∀ y z, o.toTestFace.map y = o.toTestFace.map z → B y = B z) :
    ∃ P : Space → Space, ContDiff ℝ 2 P ∧ HasCompactSupport P ∧
      EqOn P 0 (range (Forms.torusMap v.S v.w)) ∧
      ∀ y, fderiv ℝ P (movedPoint Ψ o y)
        (fderiv ℝ Ψ (o.toTestFace.map y) (o.N y)) = B y := by
  obtain ⟨Q,d,e⟩ := tube_slope o B b s
  let F := Q ∘ Ψ.symm
  let D := {x | ContDiffAt ℝ 2 F x}
  have a : IsOpen D := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 2 F x from hx).eventually (by norm_num)
  have g : range (Forms.torusMap v.S v.w) ⊆ D := by
    rw [← u.last]
    rintro _ ⟨y,rfl⟩
    have j : ContDiffAt ℝ 2 Q (Ψ.symm (movedPoint Ψ o y)) := by
      rw [movedPoint,Ψ.symm_apply_apply]
      exact d y
    exact j.comp _ (u.reg.backward.of_le (by norm_num)).contDiffAt
  obtain ⟨P,k,r,f⟩ := cut_regular v.dom.outer.periodicTorus.isCompact_range_torusMap
    a g (show (2:ℕ∞ω) ≤ 2 from le_rfl)
    (f:= F) (fun x hx => (show ContDiffAt ℝ 2 F x from hx).contDiffWithinAt)
  rw [← u.last] at f
  refine ⟨P,k,r,?_,?_⟩
  · rw [← u.last]
    rintro _ ⟨y,rfl⟩
    rw [(f _ (mem_range_self y)).self_of_nhds]
    simpa [F,movedPoint] using (e y).self_of_nhds
  intro y
  let Z := fun t : ℝ => o.toTestFace.map y + t • o.N y
  have h : HasDerivAt Z (o.N y) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (o.N y)).const_add (o.toTestFace.map y))
  have j := ((u.reg.smooth.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 h)
  have i := ((k.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 j)
  have z : Z 0 = o.toTestFace.map y := by simp [Z]
  have l : HasDerivAt (fun t : ℝ => t • B y) (B y) 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (B y)
  have w : P ∘ Ψ ∘ Z =ᶠ[𝓝 (0:ℝ)] fun t => t • B y := by
    have p := f _ (mem_range_self y)
    have m : P =ᶠ[𝓝 ((Ψ ∘ Z) 0)] F := by rw [Function.comp_apply,z]; exact p
    filter_upwards [j.continuousAt.eventually m,e y] with t ht et
    exact ht.trans (by simpa only [F,Function.comp_apply,Ψ.symm_apply_apply] using et)
  simpa only [Function.comp_apply,z,movedPoint] using i.unique (l.congr_of_eventuallyEq w)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
