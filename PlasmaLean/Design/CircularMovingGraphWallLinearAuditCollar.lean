/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditRadial

/-! # Local defining data and their assembly at both boundaries of an annulus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {Ψ : Space ≃ₜ Space} {D P Q : Set Space} {i o : CurvedFace}
    {d e : Space → ℝ} {B : Space → Space} {a : ℝ}

open Metric

structure Edge (D : Set Space) (B : Space → Space) (d : Space → ℝ) (x : Space) : Prop where
  zero : d x = 0
  regular : fderiv ℝ d x ≠ 0
  inside : ∀ᶠ y in 𝓝 x, 0 < d y → y ∈ interior D
  tangent : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ y in 𝓝 x, ‖fderiv ℝ d y (B y)‖ ≤ L * |d y|

structure Collar (D : Set Space) (B : Space → Space) (d : Space → ℝ) : Prop where
  smooth : ContDiff ℝ 2 d
  positive : ∀ x ∈ interior D, 0 < d x
  edge : ∀ x ∈ frontier D, Edge D B d x

def Tangent (Ψ : Space ≃ₜ Space) (i : CurvedFace) (B : Space → Space) : Prop :=
  ∀ z : Plane, ∃ v, fderiv ℝ (movedPoint Ψ i) z v = B (movedPoint Ψ i z)

theorem Radial.edge (g : Radial Ψ i d a) (r : RegularMove Ψ) (s : SideSign Ψ i P a)
    (c : ContDiff ℝ 2 d) (n : |a| = 1) (h : WallPath.Side D B) (t : Tangent Ψ i B)
    (q : Plane) (u : movedPoint Ψ i q ∈ frontier D)
    (p : ∀ᶠ x in 𝓝 (movedPoint Ψ i q), x ∈ P → x ∈ interior D) :
    Edge D B d (movedPoint Ψ i q) := by
  obtain ⟨Ω,o,b,m⟩ := h.ext
  refine ⟨g.zero q,g.regular r c (by intro z; simp [z] at n) q,?_,
    g.tangent r c n t q (m.contDiffAt (o.mem_nhds (b u.1)))⟩
  filter_upwards [p,g.side s q] with x k l
  exact fun z => k (l.mpr z)

theorem Edge.congr {x : Space} (h : Edge D B d x) (w : e =ᶠ[𝓝 x] d) :
    Edge D B e x := by
  refine ⟨w.self_of_nhds.trans h.zero,by rw [w.fderiv_eq]; exact h.regular,?_,?_⟩
  · filter_upwards [w,h.inside] with y hy a
    rwa [hy]
  obtain ⟨L,p,m⟩ := h.tangent
  refine ⟨L,p,?_⟩
  filter_upwards [w.eventuallyEq_nhds,m] with y hy a
  rwa [hy.fderiv_eq,hy.self_of_nhds]

theorem separate_depth (r : RegularMove Ψ) (s : SideSign Ψ i P a)
    (off : Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o))) :
    ∃ d : Space → ℝ, ContDiff ℝ 2 d ∧ (∀ q, d =ᶠ[𝓝 (movedPoint Ψ o q)] (fun _ => 1)) ∧
      (∀ x ∈ P, 0 < d x) ∧ Radial Ψ i d a := by
  let K := range (movedPoint Ψ o)
  obtain ⟨δ,p,b⟩ := (point_compact Ψ o).exists_cthickening_subset_open
    (point_compact Ψ i).isClosed.isOpen_compl (disjoint_left.mp off.symm)
  obtain ⟨d,c,m,t,z⟩ := defining r s isClosed_cthickening
    (show Disjoint (cthickening δ K) (range (movedPoint Ψ i)) from disjoint_left.mpr b)
  refine ⟨d,c,fun q => ?_,t,z⟩
  filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening p K (mem_range_self q))]
    with y hy
  exact m y (thickening_subset_cthickening _ _ hy)

theorem joint_depth (r : RegularMove Ψ) (h : WallPath.Side D B)
    (s : SideSign Ψ i P 1) (u : SideSign Ψ o Q (-1)) (p : IsOpen P) (q : IsOpen Q)
    (g : range (movedPoint Ψ i) ⊆ Q) (k : range (movedPoint Ψ o) ⊆ P)
    (off : Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o)))
    (id : interior D = P ∩ Q)
    (f : frontier D ⊆ range (movedPoint Ψ i) ∪ range (movedPoint Ψ o))
    (a : Tangent Ψ i B) (b : Tangent Ψ o B) :
    ∃ d, Collar D B d := by
  obtain ⟨d,cd,z,hd,l⟩ := separate_depth r s off
  obtain ⟨e,ce,w,he,m⟩ := separate_depth r u off.symm
  refine ⟨d*e,cd.mul ce,?_,?_⟩
  · rw [id]
    exact fun x hx => mul_pos (hd x hx.1) (he x hx.2)
  intro x hx
  rcases f hx with ⟨y,rfl⟩|⟨y,rfl⟩
  · apply Edge.congr (l.edge r s cd (by norm_num) h a y hx ?_)
    · filter_upwards [w y] with x ex
      simp only [Pi.mul_apply,ex,mul_one]
    filter_upwards [q.mem_nhds (g (mem_range_self y))] with x ex
    rw [id]
    exact fun v => ⟨v,ex⟩
  apply Edge.congr (m.edge r u ce (by norm_num) h b y hx ?_)
  · filter_upwards [z y] with x ex
    simp only [Pi.mul_apply,ex,one_mul]
  filter_upwards [p.mem_nhds (k (mem_range_self y))] with x ex
  rw [id]
  exact fun v => ⟨ex,v⟩

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
