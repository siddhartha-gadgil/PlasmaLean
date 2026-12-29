/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticColumn

/-! # Localizing a smooth vector field in a tube of the moved surface -/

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


/-- All the finite differentiability available after one spatial derivative. -/
theorem smooth_normal (a : RegularMove Ψ) (o : CurvedFace) :
    ContDiff ℝ 14 (movedNormal Ψ o) := by
  have c : ContDiff ℝ 14 (fderiv ℝ Ψ) := a.smooth.fderiv_right (by norm_num)
  have d : ContDiff ℝ 14 (fun x => (fderiv ℝ Ψ x).inverse) :=
    contDiff_iff_contDiffAt.mpr fun x =>
      ((a.invert x).contDiffAt_map_inverse (n := 14)).comp x c.contDiffAt
  have r : ContDiff ℝ 14 (conormal Ψ o) := by
    unfold conormal
    exact (ContinuousLinearMap.adjoint.contDiff.comp (d.comp o.ak.contDiff)).clm_apply
        o.normal_analytic.contDiff
  exact ((r.norm ℝ (a.conormal_ne o)).inv fun z =>
    norm_ne_zero_iff.mpr (a.conormal_ne o z)).smul r

include u

/-- A single local tube assignment suffices, since the composition with
the prescribed data is independent of the angular lift. -/
theorem tube_field {n : ℕ∞ω} (l : n ≤ 15)
    {B : BoxPoint → Space} (c : ContDiff ℝ n B)
    (e : ∀ r, Single o (fun z => B (r,z)))
    (a : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω) :
    ∃ V, ContDiff ℝ n V ∧ HasCompactSupport V ∧
      tsupport V ⊆ Ω ∩ W ∩ (closure (core v.R v.z))ᶜ ∧
      ∀ z, ∀ᶠ r in 𝓝 (0:ℝ), V (Ψ (o.tube (r,z))) = B (r,z) := by
  obtain ⟨δ,p,h⟩ := o.tube_separated
  let Y := fun x => B (Classical.epsilon (fun z : BoxPoint => |z.1| < δ ∧ o.tube z = x))
  have j (z : BoxPoint) (d : |z.1| < δ) : Y (o.tube z) = B z := by
    let y := Classical.epsilon (fun w : BoxPoint => |w.1| < δ ∧ o.tube w = o.tube z)
    have k : |y.1| < δ ∧ o.tube y = o.tube z := Classical.epsilon_spec
      (show ∃ w : BoxPoint, |w.1| < δ ∧ o.tube w = o.tube z from ⟨z,d,rfl⟩)
    obtain ⟨q,i⟩ := h _ _ k.1 d _ _ k.2
    change B (y.1,y.2) = _
    rw [q]
    exact e z.1 _ _ i
  let Y' := Y ∘ Ψ.symm
  let S := {x | ContDiffAt ℝ n Y' x}
  have g : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ f =>
    ContDiffAt.eventually (show ContDiffAt ℝ n Y' _ from f)
      (ne_of_lt (l.trans_lt (by
        exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (15 : ℕ)))))
  have f : frontier (core v.S v.w) ⊆ S := by
    rw [← Faces.last u,← u.last]
    rintro _ ⟨z,rfl⟩
    obtain ⟨D,d,w,k,_⟩ := o.tube_inverse z
    have q : D (o.toTestFace.map z) = (0,z) := by
      simpa [CurvedFace.tube,CurvedFace.ray] using w.self_of_nhds
    have sm : ∀ᶠ y in 𝓝 (o.toTestFace.map z), |(D y).1| < δ :=
      d.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [q] using p))
    have t : ContDiffAt ℝ n Y (o.toTestFace.map z) := by
      apply (c.contDiffAt.comp _ d.contDiffAt).congr_of_eventuallyEq
      filter_upwards [sm,k] with x hx kx
      exact (congrArg Y kx.symm).trans (j _ hx)
    have i : Ψ.symm (movedPoint Ψ o z) = o.toTestFace.map z := Ψ.symm_apply_apply _
    rw [← i] at t
    exact t.comp _ (u.reg.backward.of_le l).contDiffAt
  obtain ⟨D,φ,g₁,p₁,k⟩ := local_cut u (a.inter g) (subset_inter b f)
  refine ⟨φ • Y',?_,k.compact.smul_right,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases h : x ∈ tsupport φ
    · exact (k.smooth.of_le (l.trans (by norm_num))).contDiffAt.smul (k.shell h).1.1.2
    refine (contDiffAt_const (c:=(0:Space))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.eventually_mem h] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  · intro x hx
    have h := k.shell (tsupport_smul_subset_left _ _ hx)
    exact ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩
  intro z
  have i : Continuous (fun r : ℝ => Ψ (o.tube (r,z))) := by
    change Continuous (fun r : ℝ => Ψ (o.toTestFace.map z + r • -o.N z))
    fun_prop
  have l₁ : Ψ (o.tube (0,z)) ∈ D := by
    apply p₁
    rw [← Faces.last u,← u.last]
    exact ⟨z,by simp [movedPoint,CurvedFace.tube,CurvedFace.ray]⟩
  filter_upwards [i.continuousAt.eventually (g₁.eventually_mem l₁),
    continuousAt_id.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < δ by simpa using p))]
    with r hr d
  simp only [Pi.smul_apply',k.core (subset_closure hr),Pi.one_apply,one_smul,Y',
    Function.comp_apply,Homeomorph.symm_apply_apply]
  exact j _ d

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
