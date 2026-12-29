/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSolidPolar

/-! # Meridional slices of the actual trapped component -/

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
namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {a t u : ℝ} {x y : ℂ}

/-- A connected subset of the complement which meets the cell stays in the cell. -/
theorem absorb {L : Set Space} {p : Space} (h : p ∈ core R z) (hp : p ∈ L)
    (hl : IsPathConnected L) (off : L ⊆ (range (torusMap R z))ᶜ) : L ⊆ core R z := by
  intro q hq
  exact JoinedIn.trans h ((hl.joinedIn p hp q hq).mono off)

/-- The boundary and in fact the entire closed trapped component avoid the axis.
The vertical line through a point on the axis would connect it to infinity. -/
theorem off_axis (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t)
    (cp : IsCompact (closure (core R z))) {p : Space} (hp : p ∈ closure (core R z)) :
    hor p ≠ 0 := by
  have off : ∀ q ∈ range (torusMap R z), hor q ≠ 0 := by
    rintro _ ⟨⟨a,t⟩,rfl⟩
    rw [← surface,point_pack,horiz,radius]
    intro eq
    have h := congrArg norm eq
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg (pr _ _).le,norm_zero] at h
    exact (pr _ _).ne' h
  intro h
  have cl := e.periodicTorus.isCompact_range_torusMap.isClosed
  have op : IsOpen (core R z) := cl.isOpen_compl.pathComponentIn _
  have inC : p ∈ core R z := by
    by_contra hn
    exact off _ (component_frontier cl _ (op.frontier_eq.symm ▸
      (show p ∈ closure (core R z) \ core R z from ⟨hp,hn⟩))) h
  let l (r : ℝ) := p + r • coordVec 2
  have sub : range l ⊆ core R z := by
    refine absorb inC ⟨0,by simp [l]⟩ (isPathConnected_range (by unfold l; fun_prop)) ?_
    rintro _ ⟨r,rfl⟩ hf
    apply off _ hf
    simpa [l,coordVec,hor] using h
  obtain ⟨b,hb⟩ := cp.bddAbove_image (PiLp.continuous_apply 2 _ 2).continuousOn
  have k : l (b+1-p 2) 2 ≤ b := hb (mem_image_of_mem _ (subset_closure
    (sub (mem_range_self _))))
  simp [l,coordVec] at k
  linarith

/-- A section of the trapped open cell. -/
def cut (R z : ℝ → ℝ → ℝ) (v : Circle) :=
  {x : ℂ | 0 < x.re ∧ pack v x ∈ core R z}

/-- Slicing at a fixed angle preserves boundedness. -/
theorem cut_bounded (cp : IsCompact (closure (core R z))) (v : Circle) :
    Bornology.IsBounded (cut R z v) := by
  apply (cp.image back_cont).isBounded.subset
  exact fun _ hx => ⟨_,subset_closure hx.2,back_pack v hx.1.le⟩

/-- No extra planar boundary is introduced by the polar coordinate chart. -/
theorem cut_frontier (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t)
    (cp : IsCompact (closure (core R z))) (v : Circle) :
    frontier (cut R z v) ⊆ {x : ℂ | 0 < x.re ∧ pack v x ∈ frontier (core R z)} := by
  have op : IsOpen (core R z) :=
    e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have k : Continuous (pack v) := pack_cont.comp (continuous_const.prodMk continuous_id)
  have om : IsOpen (cut R z v) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (op.preimage k)
  intro x hx
  rw [om.frontier_eq] at hx
  have lo : 0 ≤ x.re := closure_minimal
    (show cut R z v ⊆ {y : ℂ | 0 ≤ y.re} from fun _ hy => hy.1.le)
    (isClosed_le continuous_const Complex.continuous_re) hx.1
  have c : pack v x ∈ closure (core R z) :=
    closure_minimal (show cut R z v ⊆ pack v ⁻¹' closure (core R z) from
      fun _ hy => subset_closure hy.2) (isClosed_closure.preimage k) hx.1
  have pos : 0 < x.re := lo.lt_of_ne (by
    intro h
    apply off_axis e pr cp c
    rw [horiz,← h,zero_smul])
  refine ⟨pos,?_⟩
  rw [op.frontier_eq]
  exact ⟨c,fun h => hx.2 ⟨pos,h⟩⟩

/-- A point on a prescribed meridian of a positive-radius torus comes from
the section at precisely that azimuth. -/
theorem trace (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t)
    (hx : 0 < x.re) (hp : pack (Circle.exp t) x ∈ range (torusMap R z)) :
    ∃ a, sectionAt R z (a,t) = x := by
  obtain ⟨⟨a,r⟩,h⟩ := hp
  rw [← surface,point_pack] at h
  obtain ⟨k,q⟩ := pack_inj (show 0 < (sectionAt R z (a,r)).re by rw [radius]; exact pr _ _) hx h
  exact ⟨a,(same e a k.symm).trans q⟩

/-- All points of the slice lie in the bounded planar filling. -/
theorem cut_inside (e : EmbeddedTorus R z) (pr : ∀ a t, 0 < R a t)
    (cp : IsCompact (closure (core R z))) (d : Sweep R z) (t : Turn) :
    cut R z (Circle.exp t) ⊆ d.base t '' Disk := by
  rw [filled]
  apply TauCeti.subset_filledHull_of_frontier_subset (cut_bounded cp _)
  intro x hx
  obtain ⟨hp,hs⟩ := cut_frontier e pr cp _ hx
  obtain ⟨a,ha⟩ := trace e pr hp
    (component_frontier e.periodicTorus.isCompact_range_torusMap.isClosed _ hs)
  exact ⟨Circle.exp a,(Circle.exp a).property,(d.curve _ a).trans ha⟩

end Solid
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
