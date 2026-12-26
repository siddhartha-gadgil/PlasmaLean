/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitCorrection
public import PlasmaLean.Design.CircularMovingGraphCurrents

/-! # Sharp angular traces for nonlinear corrections in the three regions -/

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
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient

variable {D : SurfacePair →ₗ[ℝ] (Space → Space)} {i o : CurvedFace}
    {U S L Ω : Set Space} {B : Space → Space}

/-- Smoothness of the reference field only on an open neighborhood of the
portion of a region meeting the active compact set. -/
def Reference19 (C L : Set Space) (B : Space → Space) :=
  ∃ Ω : Set Space, IsOpen Ω ∧ C ∩ L ⊆ Ω ∧ ContDiffOn ℝ 19 B Ω

theorem Reference19.regular {C : Set Space} (h : Reference19 C L B) :
    RegularOnSupport C L B := by
  obtain ⟨Ω,op,s,c⟩ := h
  exact ⟨Ω,op,s,c.of_le (by norm_num)⟩

/-- All coordinate derivatives of the weak potential at an interface
have spectral representatives at order eighteen. -/
def SharpCoordinates (i : CurvedFace) (v : gradientSpace U) :=
  ∀ (e : Plane) (T : TangentialTrace U (coordinate i e)),
    ∃ x : ScalarModes, ∀ k, realLoad (synthesis 18 x) k = T.coeff k v

/-- Simultaneous translations on all interfaces selected by the region. -/
def SharpOrbit (i o : CurvedFace) (v : gradientSpace U) :=
  ∀ d : Plane, (∀ k, |angularRate k d| ≤ R k 0) →
    ∃ P : AmbientShift, P.Translates i d ∧ P.Translates o d ∧
      HalfOrbit 18 (fun t => P.pullGradient U t v)

theorem SharpOrbit.traces {v : gradientSpace U} (h : SharpOrbit i o v)
    (mu : MeasurableSet U) (side : ∀ (P : AmbientShift) (d : Plane),
      P.Translates i d → P.Translates o d → ∀ t, P.move t '' U = U)
    {a : CurvedFace} (ha : a = i ∨ a = o) : SharpCoordinates a v := by
  obtain ⟨P,pi,po,hp⟩ := h (1,0) (fun k => by
    simp [angularRate,R]
    linarith [abs_nonneg (k.2 : ℝ)])
  obtain ⟨Q,qi,qo,hq⟩ := h (0,1) (fun k => by
    simp [angularRate,R]
    linarith [abs_nonneg (k.1 : ℝ)])
  intro e T
  exact T.realize_half (by norm_num) mu (side P _ pi po) (side Q _ qi qo)
    (by rcases ha with rfl|rfl; exact pi; exact po)
    (by rcases ha with rfl|rfl; exact qi; exact qo) hp hq

theorem ShiftEnergy.orbit (h : ShiftEnergy i o 19 D L)
    (cp : IsCompact L) (c : ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0) (mu : MeasurableSet U)
    (away : ∀ x ∈ closure U \ S, x ∉ range i.toTestFace.map ∪ range o.toTestFace.map)
    (reg : Reference19 (closure U) L B)
    (side : ∀ (P : AmbientShift) (d : Plane), P.Translates i d → P.Translates o d →
      ∀ t, P.move t '' U = U)
    (jets : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ v : gradientSpace U, WeakCorrection D U B x v →
      ∀ P : AmbientShift, (∀ t, P.move t '' U = U) → ∀ j ≤ 4, CollarJet P U S v j) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ v : gradientSpace U, WeakCorrection D U B x v →
      SharpOrbit i o v := by
  obtain ⟨Ω,op,sub,cb⟩ := reg
  have sm : ContDiff ℝ 2 (fun p : SurfacePair × Space => D p.1 p.2) := c.of_le (by norm_num)
  filter_upwards [jets,correction_half D cp sm fix mu op sub (n := 18) (q := 14)
    (by simpa using cb) (by norm_num) (by norm_num)] with x hj hr v sol d hd
  obtain ⟨P,pi,po,_,e⟩ := h.2 d d hd hd
  have sp : ContDiff ℝ 15 (D x) := c.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨P,pi,po,hr (by norm_num; exact sp) (fun z hz => h.1 x z (away z hz)) v sol P
    (side P _ pi po) (e x) (hj v sol P (side P _ pi po))⟩

/-- The four one-sided traces reach order eighteen for the actual three weak
solutions. A single dyadic displacement estimate is shared by the regions. -/
theorem ShiftEnergy.stack (h : ShiftEnergy i o 19 D L)
    (cp : IsCompact L) (c : ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {F G H : Space → Space} {K : Set Space} (sub : L ⊆ K)
    (cf : Reference19 (closure (core i.R i.z)) K F)
    (cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) K G)
    (ch : Reference19 (core o.R o.z)ᶜ K H)
    (fi : CollarH2 D (core i.R i.z) F i 4)
    (gi : CollarH2 D (core o.R o.z \ core i.R i.z) G i 4)
    (go : CollarH2 D (core o.R o.z \ core i.R i.z) G o 4)
    (ho : CollarH2 D (core o.R o.z)ᶜ H o 4) :
    ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ a b d,
      WeakCorrection D (core i.R i.z) F x a →
      WeakCorrection D (core o.R o.z \ core i.R i.z) G x b →
      WeakCorrection D (core o.R o.z)ᶜ H x d →
      SharpCoordinates i a ∧ SharpCoordinates i b ∧ SharpCoordinates o b ∧ SharpCoordinates o d := by
  have ui : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have uo : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have mg := uo.measurableSet.diff ui.measurableSet
  have mh := uo.measurableSet.compl
  obtain ⟨si,so⟩ := shell_sides i o oi oo nest
  have jf := fi.jets D ui.measurableSet (core_side i oi)
  have jh := ho.jets D mh (exterior_side o oo)
  have jg : ∀ᶠ x in 𝓝 (0 : SurfacePair), ∀ v, WeakCorrection D (core o.R o.z \ core i.R i.z) G x v →
      ∀ P : AmbientShift, (∀ t, P.move t '' (core o.R o.z \ core i.R i.z) =
        core o.R o.z \ core i.R i.z) → ∀ j ≤ 4, CollarJet P (core o.R o.z \ core i.R i.z)
          (range i.toTestFace.map ∪ range o.toTestFace.map) v j := by
    filter_upwards [gi.jets D mg si,go.jets D mg so] with x a b v sol P s j l
    exact (a v sol P s j l).union (b v sol P s j l)
  obtain ⟨Ωi,opi,bi,ci⟩ := cf
  obtain ⟨Ωg,opg,bg,cg⟩ := cg
  obtain ⟨Ωo,opo,bo,co⟩ := ch
  have inc : closure (core o.R o.z \ core i.R i.z) ⊆ closure (core o.R o.z) \ core i.R i.z :=
    closure_minimal (fun _ m => ⟨subset_closure m.1,m.2⟩) (isClosed_closure.sdiff ui)
  have ax : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq oi]; exact subset_union_right
  have rf := h.orbit cp c fix ui.measurableSet
    (fun _ m z => z.elim m.2 (pathComponentIn_subset (nest m.1)))
    ⟨Ωi,opi,fun _ m => bi ⟨m.1,sub m.2⟩,ci⟩ (fun _ _ a _ => a.core_image) jf
  have rg := h.orbit cp c fix mg (fun _ m => m.2)
    ⟨Ωg,opg,fun _ m => bg ⟨inc m.1,sub m.2⟩,cg⟩ (fun _ _ a b => a.shell_image b) jg
  have rh := h.orbit cp c fix mh
    (fun _ m z => z.elim (fun v => (show _ ∉ core o.R o.z from by
      have e := m.1; rw [uo.isClosed_compl.closure_eq] at e; exact e) (nest (ax v))) m.2)
    ⟨Ωo,opo,fun _ m => bo ⟨by have e := m.1; rw [uo.isClosed_compl.closure_eq] at e; exact e,
      sub m.2⟩,co⟩ (fun _ _ _ b => b.exterior_image) jh
  filter_upwards [rf,rg,rh] with x f g k a b d va vb vd
  exact ⟨(f a va).traces ui.measurableSet (fun _ _ i _ => i.core_image) (.inl rfl),
    (g b vb).traces mg (fun _ _ i o => i.shell_image o) (.inl rfl),
    (g b vb).traces mg (fun _ _ i o => i.shell_image o) (.inr rfl),
    (k d vd).traces mh (fun _ _ _ o => o.exterior_image) (.inr rfl)⟩

open ShapeDerivative

/-- Existence of the trace functionals as well as the endpoint representatives. -/
def RealizedCoordinates (i : CurvedFace) (v : gradientSpace U) :=
  ∀ e : Plane, ∃ (T : TangentialTrace U (coordinate i e)) (x : ScalarModes),
    ∀ k, realLoad (synthesis 18 x) k = T.coeff k v

theorem SharpCoordinates.realized {v : gradientSpace U} (h : SharpCoordinates i v)
    (weak : WeakCross i o U) (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map)) :
    RealizedCoordinates i v := by
  intro e
  obtain ⟨T⟩ := coordinate_trace weak off e
  exact ⟨T,h e T⟩
