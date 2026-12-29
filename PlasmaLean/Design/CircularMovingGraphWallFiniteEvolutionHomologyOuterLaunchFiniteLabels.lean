/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteUnique

/-! # Joint extension of time dependent labels on a collar -/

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


/-- A single, possibly discontinuous angular coordinate assignment.
Compositions with single-valued data agree locally with regular charts. -/
structure CollarLabels (Ψ : Space ≃ₜ Space) (o : CurvedFace)
    (Ω : Set Space) (A : Space → Plane) : Prop where
  op : IsOpen Ω
  near : range (movedPoint Ψ o) ⊆ Ω
  face : ∀ z, o.toTestFace.map (A (movedPoint Ψ o z)) = o.toTestFace.map z
  patch : ∀ x ∈ Ω, ∃ D : Space → Plane, ContDiffAt ℝ 3 D x ∧
    ∀ᶠ y in 𝓝 x, o.toTestFace.map (A y) = o.toTestFace.map (D y)

theorem collar_labels (r : RegularMove Ψ) (o : CurvedFace) :
    ∃ Ω A, CollarLabels Ψ o Ω A := by
  obtain ⟨δ,p,sep⟩ := o.separated
  let A := fun x : Space =>
    (Classical.epsilon (fun z : BoxPoint => |z.1| < δ ∧ o.tube z = Ψ.symm x)).2
  have e (x : Space) (z : BoxPoint) (k : |z.1| < δ) (w : o.tube z = Ψ.symm x) :
      o.toTestFace.map (A x) = o.toTestFace.map z.2 := by
    let y := Classical.epsilon (fun y : BoxPoint => |y.1| < δ ∧ o.tube y = Ψ.symm x)
    have h : |y.1| < δ ∧ o.tube y = Ψ.symm x :=
      Classical.epsilon_spec (show ∃ y : BoxPoint, |y.1| < δ ∧ o.tube y = Ψ.symm x from ⟨z,k,w⟩)
    obtain ⟨a,ha,b,c⟩ := equivalent o y.2
    obtain ⟨a',ha',b',c'⟩ := equivalent o z.2
    change o.toTestFace.map y.2 = _
    rw [← b,← b']
    exact (sep _ _ h.1 k a ha a' ha' ((c _).trans
      (h.2.trans (w.symm.trans (c' _).symm)))).2
  let Ω := {x | ∃ D : Space → Plane, ContDiffAt ℝ 3 D x ∧
    ∀ᶠ y in 𝓝 x, o.toTestFace.map (A y) = o.toTestFace.map (D y)}
  refine ⟨Ω,A,?_,?_,?_,fun _ h => h⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨D,c,f⟩
    filter_upwards [c.eventually (by simp),f.eventually_nhds] with y cy fy
    exact ⟨D,cy,fy⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨T,d,l,f,_⟩ := o.tube_inverse z
    have a : T (o.toTestFace.map z) = (0,z) := by
      simpa [CurvedFace.tube,CurvedFace.ray] using l.self_of_nhds
    have q : Ψ.symm (movedPoint Ψ o z) = o.toTestFace.map z := Ψ.symm_apply_apply _
    have j : ContDiffAt ℝ 3 T (Ψ.symm (movedPoint Ψ o z)) := by rw [q]; exact d.contDiffAt
    refine ⟨Prod.snd ∘ T ∘ Ψ.symm,
      (j.comp _ ((r.backward.of_le (by norm_num)).contDiffAt)).snd,?_⟩
    rw [← q] at f
    have k := j.continuousAt.fst.abs.eventually
      (gt_mem_nhds (show |(T (Ψ.symm (movedPoint Ψ o z))).1| < δ by simpa [q,a] using p))
    filter_upwards [Ψ.symm.continuous.continuousAt.eventually k,
      Ψ.symm.continuous.continuousAt.eventually f] with y b g
    exact e y (T (Ψ.symm y)) b g
  intro z
  exact e _ (0,z) (by simpa using p) (by simp [movedPoint,CurvedFace.tube,CurvedFace.ray])

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
