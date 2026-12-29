/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFunctional

/-! # Uniform scalar angle charts near a moved pressure surface -/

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




namespace FourierTest

/-- A possibly discontinuous angle branch with locally smooth representatives
on every periodic label, common to all labels and all their derivatives. -/
def Branch (A a : Space → Plane) (y : Space) : Prop :=
  ∀ᶠ z in 𝓝 y, ∀ h : Plane → ℝ, Periodic h → h (A z) = h (a z)

theorem branches {Ψ : Space ≃ₜ Space} (o : CurvedFace) (c : RegularMove Ψ) :
    ∃ A : Space → Plane,
      (∀ h : Plane → ℝ, Periodic h → ∀ q, h (A (movedPoint Ψ o q)) = h q) ∧
      ∀ y ∈ range (movedPoint Ψ o), ∃ a : Space → Plane, ContDiffAt ℝ 2 a y ∧
        Branch A a y := by
  classical
  obtain ⟨δ,p,sep⟩ := o.separated
  let B (x : Space) := ∃ z : BoxPoint, |z.1| < δ ∧ o.tube z = x
  let P := fun x => if h : B x then h.choose.2 else (0:Plane)
  have e (z : BoxPoint) (k : |z.1| < δ) : o.toTestFace.map (P (o.tube z)) =
      o.toTestFace.map z.2 := by
    have h : B (o.tube z) := ⟨z,k,rfl⟩
    rw [show P (o.tube z) = _ from dite_eq_left h]
    obtain ⟨a,ha,b,c⟩ := equivalent o h.choose.2
    obtain ⟨a',ha',b',c'⟩ := equivalent o z.2
    rw [← b,← b']
    exact (sep _ _ h.choose_spec.1 k a ha a' ha' ((c _).trans
      (h.choose_spec.2.trans (c' _).symm))).2
  refine ⟨P ∘ Ψ.symm,?_,?_⟩
  · intro h ph q
    apply o.descends ph.first ph.second
    simpa [movedPoint,CurvedFace.tube,CurvedFace.ray] using e (0,q) (by simpa using p)
  rintro _ ⟨q,rfl⟩
  obtain ⟨T,d,l,r,_⟩ := o.tube_inverse q
  have a : T (o.toTestFace.map q) = (0,q) := by simpa [CurvedFace.tube,CurvedFace.ray] using l.self_of_nhds
  have small : ∀ᶠ z in 𝓝 (o.toTestFace.map q), |(T z).1| < δ :=
    d.continuousAt.fst.abs.eventually (gt_mem_nhds (by simpa [a] using p))
  have tend : Tendsto Ψ.symm (𝓝 (movedPoint Ψ o q)) (𝓝 (o.toTestFace.map q)) := by
    simpa [movedPoint] using Ψ.symm.continuous.tendsto (movedPoint Ψ o q)
  have an : ContDiffAt ℝ 2 T (Ψ.symm (movedPoint Ψ o q)) := by
    simpa [movedPoint] using (d.contDiffAt : ContDiffAt ℝ 2 T (o.toTestFace.map q))
  have sm : ContDiff ℝ 2 Ψ.symm := c.backward.of_le (by norm_num)
  refine ⟨fun z => (T (Ψ.symm z)).2,(an.comp _ sm.contDiffAt).snd,?_⟩
  filter_upwards [tend.eventually small,tend.eventually r] with z hz y h ph
  apply o.descends ph.first ph.second
  exact (congrArg (o.toTestFace.map ∘ P) y).symm.trans (e _ hz)

def chartSet (A : Space → Plane) (B : ℝ) : Set Space :=
  {x | ∃ a : Space → Plane, ContDiffAt ℝ 2 a x ∧ Branch A a x ∧ ‖fderiv ℝ a x‖ ≤ B}

theorem charts {Ψ : Space ≃ₜ Space} (o : CurvedFace) (c : RegularMove Ψ) :
    ∃ (A : Space → Plane) (B : ℝ), 0 ≤ B ∧
      (∀ h : Plane → ℝ, Periodic h → ∀ q, h (A (movedPoint Ψ o q)) = h q) ∧
      range (movedPoint Ψ o) ⊆ interior (chartSet A B) := by
  obtain ⟨A,e,k⟩ := branches o c
  have mono : Monotone (fun B => interior (chartSet A B)) := by
    intro C D l
    apply interior_mono
    rintro _ ⟨a,g,p,q⟩
    exact ⟨a,g,p,q.trans l⟩
  have loc (y) (h : y ∈ range (movedPoint Ψ o)) : ∃ B, y ∈ interior (chartSet A B) := by
    obtain ⟨a,g,p⟩ := k y h
    refine ⟨‖fderiv ℝ a y‖ + 1,mem_interior_iff_mem_nhds.mpr ?_⟩
    have l : ∀ᶠ z in 𝓝 y, ‖fderiv ℝ a z‖ < ‖fderiv ℝ a y‖ + 1 :=
      (g.continuousAt_fderiv (by norm_num)).norm.eventually (gt_mem_nhds (lt_add_one _))
    unfold Branch at p
    filter_upwards [g.eventually (by norm_num),p.eventually_nhds,l] with z j u b
    exact ⟨a,j,u,b.le⟩
  obtain ⟨B,h⟩ := (FiniteLift.compact_surface Ψ o).elim_directed_cover
    (fun B => interior (chartSet A B)) (fun _ => isOpen_interior)
    (fun y hy => mem_iUnion.mpr (loc y hy)) mono.directed_le
  exact ⟨A,|B|,abs_nonneg B,e,h.trans (mono (le_abs_self B))⟩

end FourierTest

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
