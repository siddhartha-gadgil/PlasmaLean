/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointCarrier

/-! # Interior and exterior normal motion near a curved face -/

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


variable {D K W : Set Space} {V B A L X : Space → Space} {T Φ : Space ≃ₜ Space}
    {δ : ℝ}

namespace Endpoint

variable {i : CurvedFace} {σ : ℝ}

theorem Carries.shift (a : Carries i V σ) (q : Plane) {r : ℝ} (pr : 0 < r) :
    ∀ᶠ p : ℝ × Space in 𝓝 (0,i.toTestFace.map q),
      ∃ s : ℝ, ∃ z : Plane, |s| < r ∧ |s+p.1*σ| < r ∧
        p.2 = i.tube (s,z) ∧ p.2+p.1 • V p.2 = i.tube (s+p.1*σ,z) := by
  obtain ⟨T,an,left,right,_⟩ := i.tube_inverse q
  have base : T (i.toTestFace.map q) = (0,q) := by
    simpa [CurvedFace.tube,CurvedFace.ray] using left.self_of_nhds
  let x : ℝ × Space := (0,i.toTestFace.map q)
  have t : ContinuousAt (fun p : ℝ × Space => T p.2) x :=
    (show ContinuousAt T x.2 from an.continuousAt).comp (continuousAt_snd (p := x))
  have s : ∀ᶠ p in 𝓝 x, |(T p.2).1| < r :=
    t.fst.abs.eventually (gt_mem_nhds (by simpa [x,base] using pr))
  have h : ∀ᶠ p in 𝓝 x, |(T p.2).1+p.1*σ| < r :=
    (t.fst.add (continuousAt_fst.mul continuousAt_const)).abs.eventually
      (gt_mem_nhds (by simpa [x,base] using pr))
  have m : Tendsto (fun p : ℝ × Space => T p.2) (𝓝 x) (𝓝 ((0:ℝ),q)) := by
    simpa [x,base] using t.tendsto
  filter_upwards [s,h,m.eventually (a q), (continuous_snd.tendsto x).eventually right]
    with p sp hp vp yp
  refine ⟨(T p.2).1,(T p.2).2,sp,hp,yp.symm,?_⟩
  have k : V p.2 = σ • (-i.N (T p.2).2) := by
    exact (congrArg V yp.symm).trans vp
  rw [k]
  exact (congrArg (· + p.1 • σ • (-i.N (T p.2).2)) yp.symm).trans
    (by simp only [CurvedFace.tube,CurvedFace.ray,add_smul,mul_smul,add_assoc])

theorem Carries.inside (a : Carries i V (-1)) (c : Continuous V)
    (o : i.Outward (core i.R i.z)) : Advances (core i.R i.z) V := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  intro x hx
  rw [i.closure_core_eq o] at hx
  rcases hx with hx | ⟨q,rfl⟩
  · filter_upwards [already_inside c (by rwa [op.interior_eq] : x ∈ interior (core i.R i.z))]
      with p h _ _
    exact h
  obtain ⟨r,pr,out⟩ := o
  filter_upwards [a.shift q pr] with p h m t
  obtain ⟨s,z,ls,lp,y,e⟩ := h
  have neg : s ≤ 0 := by
    by_contra! pos
    exact (out s ⟨pos,(lt_of_le_of_lt (le_abs_self _) ls)⟩ z).2 (y ▸ m)
  have p' : 0 < -(s + p.1 * -1) := by linarith
  have k := (out _ ⟨p',(neg_le_abs _).trans_lt lp⟩ z).1
  rw [neg_neg] at k
  rw [op.interior_eq,e]
  exact k

theorem Carries.outside (a : Carries i V 1) (c : Continuous V)
    (o : i.Outward (core i.R i.z)) : Advances (core i.R i.z)ᶜ V := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  intro x hx
  by_cases n : x ∈ interior (core i.R i.z)ᶜ
  · filter_upwards [already_inside c n] with p h _ _
    exact h
  rw [interior_compl,notMem_compl_iff,i.closure_core_eq o] at n
  rw [op.isClosed_compl.closure_eq] at hx
  rcases n with n | ⟨q,rfl⟩
  · exact (hx n).elim
  obtain ⟨r,pr,out⟩ := o
  filter_upwards [a.shift q pr] with p h m t
  obtain ⟨s,z,ls,lp,y,e⟩ := h
  rw [op.isClosed_compl.closure_eq,y] at m
  have pos : 0 ≤ s := by
    by_contra! neg
    have k := (out (-s) ⟨neg_pos.mpr neg,(neg_le_abs _).trans_lt ls⟩ z).1
    rw [neg_neg] at k
    exact m k
  rw [interior_compl,e]
  exact (out _ ⟨by linarith, (le_abs_self _).trans_lt lp⟩ z).2

end Endpoint

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
