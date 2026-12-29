/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterObservedObstruction

/-! # A smooth projection to the outer torus on a whole neighborhood -/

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


theorem equivalent (o : CurvedFace) (q : Plane) :
    ∃ p ∈ angularCell, o.toTestFace.map p = o.toTestFace.map q ∧
      ∀ r, o.tube (r,p) = o.tube (r,q) := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.1 0
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos q.2 0
  rw [zero_add] at hm hn
  let p : Plane := (q.1 - m • (2*π), q.2 - n • (2*π))
  let v : Plane := (2*π*m,2*π*n)
  have eq : p + v = q := by ext <;> simp [p,v,zsmul_eq_mul,mul_comm]
  have per (z) : o.toTestFace.map (z+v) = o.toTestFace.map z :=
    periodic_add_int o.emb.periodicTorus.torusMap_add_θ o.emb.periodicTorus.torusMap_add_φ z m n
  refine ⟨p,⟨Ico_subset_Icc_self hm,Ico_subset_Icc_self hn⟩,?_⟩
  rw [← eq]
  simp only [CurvedFace.tube,CurvedFace.ray,per,o.per v per]
  exact ⟨trivial,fun _ => trivial⟩

theorem projection (o : CurvedFace) :
    ∃ P : Space → Space, MapsTo P univ (range o.toTestFace.map) ∧
      EqOn P id (range o.toTestFace.map) ∧ ∀ y ∈ range o.toTestFace.map, ContDiffAt ℝ 2 P y := by
  classical
  obtain ⟨δ,p,sep⟩ := o.separated
  let B (x : Space) := ∃ z : BoxPoint, |z.1| < δ ∧ o.tube z = x
  let P := fun x => if h : B x then o.toTestFace.map h.choose.2 else o.toTestFace.map 0
  have e (z : BoxPoint) (k : |z.1| < δ) : P (o.tube z) = o.toTestFace.map z.2 := by
    have h : B (o.tube z) := ⟨z,k,rfl⟩
    rw [show P (o.tube z) = _ from dite_eq_left h]
    obtain ⟨a,ha,b,c⟩ := equivalent o h.choose.2
    obtain ⟨a',ha',b',c'⟩ := equivalent o z.2
    rw [← b,← b']
    exact (sep _ _ h.choose_spec.1 k a ha a' ha' ((c _).trans
      (h.choose_spec.2.trans (c' _).symm))).2
  refine ⟨P,?_,?_,?_⟩
  · intro y _
    dsimp only [P]
    split <;> exact mem_range_self _
  · rintro _ ⟨q,rfl⟩
    simpa [CurvedFace.tube,CurvedFace.ray] using e (0,q) (by simpa using p)
  rintro _ ⟨q,rfl⟩
  obtain ⟨T,d,l,r,_⟩ := o.tube_inverse q
  have a : T (o.toTestFace.map q) = (0,q) := by simpa [CurvedFace.tube,CurvedFace.ray] using l.self_of_nhds
  have c : ContDiffAt ℝ 2 (fun y => o.toTestFace.map (T y).2) (o.toTestFace.map q) :=
    (o.ak _ trivial).contDiffAt.comp _ d.contDiffAt.snd
  refine c.congr_of_eventuallyEq ?_
  filter_upwards [r,d.continuousAt.fst.abs.eventually (gt_mem_nhds
    (show |(T (o.toTestFace.map q)).1| < δ by simpa [a] using p))] with y g h
  exact (congrArg P g).symm.trans (e _ h)

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
