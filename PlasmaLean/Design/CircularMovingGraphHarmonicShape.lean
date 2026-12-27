/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSidePatch
public import PlasmaLean.Design.CircularMovingGraphHarmonicSides

/-! # Existence of the classical linearized vacuum response -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

open scoped Manifold
open Metric
variable {u : Space → ℝ} {W : Space → Space}

open ShapeDerivative

/-- A single weak solution represents all three classical shape fields. -/
def MatchedShape {i o : CurvedFace} {h k : Plane → ℝ} (a : ShapeDerivative i o h k) :=
  ∃ w : WeakShape 14 i o h k,
    w.innerSide.val =ᵐ[volume.restrict (core i.R i.z)] a.innerSide.Y ∧
    w.shell.val =ᵐ[volume.restrict (core o.R o.z \ core i.R i.z)] a.shell.Y ∧
    w.outside.val =ᵐ[volume.restrict (core o.R o.z)ᶜ] a.outside.Y

theorem WeakShape.matched_fields {n : ℕ} {i o : CurvedFace} {h k : Plane → ℝ}
    (w : WeakShape n i o h k) (hn : 14 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ch : ContDiff ℝ 11 h) (ph : Periodic h) (ck : ContDiff ℝ 11 k) (pk : Periodic k) :
    ∃ a : ShapeDerivative i o h k, ContDiff ℝ 2 a.shell.Y ∧
      w.innerSide.val =ᵐ[volume.restrict (core i.R i.z)] a.innerSide.Y ∧
      w.shell.val =ᵐ[volume.restrict (core o.R o.z \ core i.R i.z)] a.shell.Y ∧
      w.outside.val =ᵐ[volume.restrict (core o.R o.z)ᶜ] a.outside.Y := by
  obtain ⟨⟨F,cf,ef⟩,⟨G,cg,eg⟩,⟨H,cd,ed⟩⟩ :=
    w.classical_fields hn oi oo axis ci co nest ch ph ck pk
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have hd : closure (interior (core i.R i.z)) = closure (core i.R i.z) := by rw [op.interior_eq]
  obtain ⟨a,ha⟩ := harmonic_side_exact (core_measurable i) w.innerData (cf.of_le (by norm_num)) ef.symm hd
    (core_patch i oi (cf.of_le (by norm_num))) (.inl ci)
  obtain ⟨b,hb⟩ := harmonic_side_exact (shell_measurable i o) w.shellData (cg.of_le (by norm_num)) eg.symm
    (shell_closed i o oi nest) (shell_patch i o oi oo nest (cg.of_le (by norm_num))) (.inl (co.diff op))
  obtain ⟨R,pR,bnd⟩ := co.isBounded.subset_ball_lt 0 0
  have far : {x : Space | R < ‖x‖} ⊆ (core o.R o.z)ᶜ := by
    intro x h m
    exact (not_lt.mpr (le_of_lt (show R < ‖x‖ from h)))
      (by simpa [mem_ball] using bnd (subset_closure m))
  obtain ⟨d,hz⟩ := harmonic_side_exact (core_measurable o).compl w.outerData (cd.of_le (by norm_num)) ed.symm
    (exterior_closed o oo) (exterior_patch o oo (cd.of_le (by norm_num))) (.inr ⟨R,pR,far⟩)
  exact ⟨w.classical oi oo axis ci co nest (ch.of_le (by norm_num)) ph
    (ck.of_le (by norm_num)) pk a b d (ha.symm ▸ ef.symm) (hb.symm ▸ eg.symm) (hz.symm ▸ ed.symm),
    (show ContDiff ℝ 2 b.Y by rw [hb]; exact cg),
    ha.symm ▸ ef.symm, hb.symm ▸ eg.symm, hz.symm ▸ ed.symm⟩

theorem WeakShape.regular_fields {n : ℕ} {i o : CurvedFace} {h k : Plane → ℝ}
    (w : WeakShape n i o h k) (hn : 14 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ch : ContDiff ℝ 11 h) (ph : Periodic h) (ck : ContDiff ℝ 11 k) (pk : Periodic k) :
    ∃ a : ShapeDerivative i o h k, ContDiff ℝ 2 a.shell.Y := by
  obtain ⟨a,c,_⟩ := w.matched_fields hn oi oo axis ci co nest ch ph ck pk
  exact ⟨a,c⟩

theorem WeakShape.harmonic_fields {n : ℕ} {i o : CurvedFace} {h k : Plane → ℝ}
    (w : WeakShape n i o h k) (hn : 14 ≤ n)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ch : ContDiff ℝ 11 h) (ph : Periodic h) (ck : ContDiff ℝ 11 k) (pk : Periodic k) :
    Nonempty (ShapeDerivative i o h k) := by
  obtain ⟨a,_⟩ := w.regular_fields hn oi oo axis ci co nest ch ph ck pk
  exact ⟨a⟩

/-- No classical shape solvability hypothesis is required. -/
theorem matched_harmonic_shape (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {h k : Plane → ℝ} (ch : ContDiff ℝ 15 h) (ph : Periodic h)
    (ck : ContDiff ℝ 15 k) (pk : Periodic k) :
    ∃ a : ShapeDerivative i o h k, ContDiff ℝ 2 a.shell.Y ∧ MatchedShape a := by
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  obtain ⟨w⟩ := weak_shape i o (n := 14) (by norm_num) oi oo axis ci co nest
    (by norm_num; exact ch) ph (by norm_num; exact ck) pk
  obtain ⟨a,c,m⟩ := w.matched_fields le_rfl oi oo axis ci co nest
    (ch.of_le (by norm_num)) ph (ck.of_le (by norm_num)) pk
  exact ⟨a,c,w,m⟩

theorem regular_harmonic_shape (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {h k : Plane → ℝ} (ch : ContDiff ℝ 15 h) (ph : Periodic h)
    (ck : ContDiff ℝ 15 k) (pk : Periodic k) :
    ∃ a : ShapeDerivative i o h k, ContDiff ℝ 2 a.shell.Y := by
  obtain ⟨a,c,_⟩ := matched_harmonic_shape i o oi oo ci co nest ch ph ck pk
  exact ⟨a,c⟩

/-- No classical shape solvability hypothesis is required. -/
theorem harmonic_shape (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {h k : Plane → ℝ} (ch : ContDiff ℝ 15 h) (ph : Periodic h)
    (ck : ContDiff ℝ 15 k) (pk : Periodic k) :
    Nonempty (ShapeDerivative i o h k) := by
  obtain ⟨a,_⟩ := regular_harmonic_shape i o oi oo ci co nest ch ph ck pk
  exact ⟨a⟩

def spectral_shape (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {s : ℕ} (hs : 19 ≤ s) (x : SurfacePair) :
    ShapeDerivative i o (synthesis s x.1) (synthesis s x.2) :=
  Classical.choose (matched_harmonic_shape i o oi oo ci co nest
    (synthesis_smooth (m := 15) hs x.1) (synthesis_periodic x.1)
    (synthesis_smooth (m := 15) hs x.2) (synthesis_periodic x.2))

theorem spectral_shape_regular (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {s : ℕ} (hs : 19 ≤ s) (x : SurfacePair) :
    ContDiff ℝ 2 (spectral_shape i o oi oo ci co nest hs x).shell.Y :=
  (Classical.choose_spec (matched_harmonic_shape i o oi oo ci co nest
    (synthesis_smooth (m := 15) hs x.1) (synthesis_periodic x.1)
    (synthesis_smooth (m := 15) hs x.2) (synthesis_periodic x.2))).1

theorem spectral_shape_matched (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {s : ℕ} (hs : 19 ≤ s) (x : SurfacePair) :
    MatchedShape (spectral_shape i o oi oo ci co nest hs x) :=
  (Classical.choose_spec (matched_harmonic_shape i o oi oo ci co nest
    (synthesis_smooth (m := 15) hs x.1) (synthesis_periodic x.1)
    (synthesis_smooth (m := 15) hs x.2) (synthesis_periodic x.2))).2

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
