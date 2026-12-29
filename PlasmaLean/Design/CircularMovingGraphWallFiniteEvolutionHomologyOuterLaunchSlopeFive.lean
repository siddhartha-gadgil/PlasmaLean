/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellTrace

/-! # Recovering the full normal derivative of a smooth velocity -/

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


def normalVector (Ψ : Space ≃ₜ Space) (o : CurvedFace) (V : Space → Space) (y : Plane) :=
  fderiv ℝ V (movedPoint Ψ o y) (movedNormal Ψ o y)

def strain (Ψ : Space ≃ₜ Space) (o : CurvedFace) (V : Space → Space) (y : Plane) :=
  ⟪normalVector Ψ o V y,movedNormal Ψ o y⟫

def Single (o : CurvedFace) (B : Plane → Space) :=
  ∀ y z, o.toTestFace.map y = o.toTestFace.map z → B y = B z

theorem vector_single (Ψ : Space ≃ₜ Space) (o : CurvedFace) (V : Space → Space) :
    Single o (normalVector Ψ o V) := by
  intro y z e
  dsimp only [normalVector,movedPoint]
  rw [e,movedNormal_descends Ψ o _ _ e]

theorem vector_rate (r : RegularMove Ψ) (o : CurvedFace) (c : ContDiff ℝ 14 V) :
    ContDiff ℝ 5 (normalVector Ψ o V) :=
  ((c.fderiv_right (by norm_num)).comp ((r.point_smooth o).of_le (by norm_num))).clm_apply
    ((r.normal_smooth o).of_le (by norm_num))

theorem strain_five (r : RegularMove Ψ) (o : CurvedFace) (c : ContDiff ℝ 14 V) :
    FaceRegular o 5 (strain Ψ o V) := by
  refine ⟨(vector_rate r o c).inner ℝ ((r.normal_smooth o).of_le (by norm_num)),?_⟩
  intro y z e
  rw [strain,strain,vector_single Ψ o V _ _ e,movedNormal_descends Ψ o _ _ e]

include u

theorem trace_identity {T : Plane → Space} (c : V ∘ movedPoint Ψ o = T) :
    EqOn X V (range (Forms.torusMap v.S v.w)) ↔ X ∘ movedPoint Ψ o = T := by
  rw [← u.last,← c]
  constructor
  · exact fun g => funext fun z => g (mem_range_self z)
  rintro d _ ⟨z,rfl⟩
  exact congrFun d z

theorem strain_shift (x : ContDiff ℝ 1 X) (c : ContDiff ℝ 1 V)
    (e : EqOn X V (range (Forms.torusMap v.S v.w))) :
    divergenceShift Ψ o X V = strain Ψ o X - strain Ψ o V := by
  funext z
  have m := normal_entry u x c e z
  rw [← u.last] at m
  exact m

/-- Prescribe all three components of the normal derivative while
retaining the entire trace. -/
theorem prescribe_derivative (c : ContDiff ℝ 14 V)
    {T : Plane → Space} (w : ContDiff ℝ 5 T) (e : Single o T)
    (a : IsOpen Ω) (h : frontier (core v.S v.w) ⊆ Ω) :
    ∃ X : Space → Space, ContDiff ℝ 5 X ∧ HasCompactSupport X ∧
      tsupport X ⊆ Ω ∩ W ∩ (closure (core v.R v.z))ᶜ ∧
      EqOn X V (range (Forms.torusMap v.S v.w)) ∧ normalVector Ψ o X = T := by
  let B := T - normalVector Ψ o V
  have b : ContDiff ℝ 5 B := w.sub (vector_rate u.reg o c)
  have t : Single o B := by
    intro y z j
    dsimp only [B,Pi.sub_apply]
    rw [e _ _ j,vector_single Ψ o V _ _ j]
  obtain ⟨P,d,_,_,g⟩ := u.reg.trace o (n:=5) (by norm_num) b t isClosed_empty (empty_disjoint _)
  obtain ⟨s,l,_,_,j⟩ := u.reg.defining o isClosed_empty (empty_disjoint _)
  obtain ⟨D,χ,r,m,k⟩ := local_cut u a h
  let X := χ • (V + s • P)
  have q (x) (hx : x ∈ range (Forms.torusMap v.S v.w)) : X =ᶠ[𝓝 x] V + s • P := by
    filter_upwards [r.mem_nhds (m ((Faces.last u).subset hx))] with y hy
    simp only [X,Pi.smul_apply',k.core (subset_closure hy),Pi.one_apply,one_smul]
  have f : ContDiff ℝ 5 (s • P) := (l.of_le (by norm_num)).smul d
  refine ⟨X,(k.smooth.of_le (by norm_num)).smul ((c.of_le (by norm_num)).add f),
    k.compact.smul_right,(tsupport_smul_subset_left _ _).trans k.shell,?_,?_⟩
  · intro x hx
    rw [(q _ hx).self_of_nhds]
    rw [← u.last] at hx
    obtain ⟨y,rfl⟩ := hx
    simp [(j y).1]
  funext y
  have i := q (movedPoint Ψ o y) (by rw [u.last]; exact mem_range_self _)
  rw [normalVector,i.fderiv_eq,fderiv_add (c.differentiable (by norm_num) _)
    (f.differentiable (by norm_num) _),
    fderiv_smul (l.differentiable (by norm_num) _) (d.differentiable (by norm_num) _),
    (j y).1,zero_smul,zero_add,g]
  change normalVector Ψ o V y + fderiv ℝ s (movedPoint Ψ o y) (movedNormal Ψ o y) • B y = _
  rw [← inner_gradient_left,(j y).2,real_inner_self_eq_norm_sq,u.reg.normal_unit,one_pow,one_smul]
  exact add_sub_cancel _ _

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
