/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitStack
public import PlasmaLean.Design.CircularMovingGraphStackRecovery

/-! # Order-eighteen angular traces on the recovered stack -/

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


open ShapeDerivative

/-- The order-nineteen graph construction, retaining simultaneous order-eighteen
spectral realizations of all four one-sided angular traces of the corrections. -/
theorem graph_stack_sharp (i o : CurvedFace) (pi : ∀ a b, 0 < i.R a b)
    (po : ∀ a b, 0 < o.R a b) {K U V : Set Space}
    (dom : Stress.StackDomains i.R i.z o.R o.z U V K)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (inside : closure (core o.R o.z) ⊆ interior K)
    {F G H : Space → Space}
    (cf : Reference19 (closure (core i.R i.z)) (interior K) F)
    (cg : Reference19 (closure (core o.R o.z) \ core i.R i.z) (interior K) G)
    (ch : Reference19 (core o.R o.z)ᶜ (interior K) H)
    (vf : ∀ x ∈ core i.R i.z ∩ interior K, fieldCurl F x = 0 ∧ fieldDiv F x = 0)
    (vg : ∀ x ∈ (core o.R o.z \ core i.R i.z) ∩ interior K, fieldCurl G x = 0 ∧ fieldDiv G x = 0)
    (vh : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldCurl H x = 0 ∧ fieldDiv H x = 0)
    (fi : ∀ q, F (i.toTestFace.map q) = i.X (i.toTestFace.map q))
    (gi : ∀ q, G (i.toTestFace.map q) = i.Y (i.toTestFace.map q))
    (go : ∀ q, G (o.toTestFace.map q) = o.X (o.toTestFace.map q))
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    ∃ (D : SurfacePair →ₗ[ℝ] (Space → Space)) (L : Set Space),
      IsCompact L ∧ L ⊆ interior K ∧ circle 0 ∉ L ∧
      ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2) ∧
      (∀ x y, y ∉ L → D x y = 0) ∧
      ShiftEnergy i o 19 D L ∧
      Responds D (core i.R i.z) F (fun t => shapeWork i i.X (synthesis 19 t.1)) ∧
      Responds D (core o.R o.z \ core i.R i.z) G
        (fun t Y => shapeWork o o.X (synthesis 19 t.2) Y - shapeWork i i.Y (synthesis 19 t.1) Y) ∧
      Responds D (core o.R o.z)ᶜ H (fun t Y => -shapeWork o o.Y (synthesis 19 t.2) Y) ∧
      CollarH1 D (core i.R i.z) F i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G i ∧
      CollarH1 D (core o.R o.z \ core i.R i.z) G o ∧
      CollarH1 D (core o.R o.z)ᶜ H o ∧
      CollarH2 D (core i.R i.z) F i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G i 4 ∧
      CollarH2 D (core o.R o.z \ core i.R i.z) G o 4 ∧
      CollarH2 D (core o.R o.z)ᶜ H o 4 ∧
      ∀ᶠ x in 𝓝 (0 : SurfacePair), ∃ Φ : Space ≃ₜ Space, (∀ y, Φ y = y + D x y) ∧
        RegularMove Φ ∧
        (∃ a b c, WeakCorrection D (core i.R i.z) F x a ∧
          WeakCorrection D (core o.R o.z \ core i.R i.z) G x b ∧
          WeakCorrection D (core o.R o.z)ᶜ H x c ∧
          WeakStack Φ i o K F G H a b c ∧
          RealizedCoordinates i a ∧ RealizedCoordinates i b ∧
          RealizedCoordinates o b ∧ RealizedCoordinates o c ∧
          ∀ S : Set Space, IsCompact S → S ⊆ interior K →
          Recovered (Φ '' core i.R i.z) S (transported Φ (F + a.val)) ∧
          Recovered (Φ '' (core o.R o.z \ core i.R i.z)) S (transported Φ (G + b.val)) ∧
          Recovered (Φ '' (core o.R o.z)ᶜ) S (transported Φ (H + c.val))) ∧
        (∀ q, Φ (i.toTestFace.map q) = i.chart (synthesis 19 x.1) q) ∧
        (∀ q, Φ (o.toTestFace.map q) = o.chart (synthesis 19 x.2) q) ∧
        Φ '' core i.R i.z = core (i.movedR 19 x.1) (i.movedZ 19 x.1) ∧
        Φ '' core o.R o.z = core (o.movedR 19 x.2) (o.movedZ 19 x.2) ∧
        Stress.StackDomains (i.movedR 19 x.1) (i.movedZ 19 x.1)
          (o.movedR 19 x.2) (o.movedZ 19 x.2) (Φ '' U) (Φ '' V) K ∧
        closure (Φ '' core i.R i.z) ⊆ Φ '' core o.R o.z ∧
        closure (Φ '' core o.R o.z) ⊆ interior K := by
  obtain ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,t₁,t₂,t₃,t₄,ev⟩ :=
    graph_stack_recovery i o (s := 19) le_rfl pi po dom oi oo nest inside
      cf.regular cg.regular ch.regular vf vg vh fi gi go ho
  refine ⟨D,L,cp,sub,base,c,fix,shift,a,b,d,bi,bg,bg',bo,t₁,t₂,t₃,t₄,?_⟩
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go'⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go' _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have sep : Disjoint (range i.toTestFace.map) (range o.toTestFace.map) := by
    apply disjoint_left.mpr
    intro p hp
    have m : p ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr hp
    exact pathComponentIn_subset (nest m)
  have ax := nest (subset_closure axis)
  obtain ⟨wi,wo⟩ := weak_cross_shell i o oi oo axis dom.ci dom.co nest
  filter_upwards [ev,shift.stack cp c fix oi oo nest sub cf cg ch t₁ t₂ t₃ t₄] with x ex sharp
  obtain ⟨Φ,eq,reg,⟨u,v,w,hu,hv,hw,stack,recovered⟩,geom⟩ := ex
  obtain ⟨z₁,z₂,z₃,z₄⟩ := sharp u v w hu hv hw
  exact ⟨Φ,eq,reg,⟨u,v,w,hu,hv,hw,stack,
    z₁.realized (weak_cross_core i o oi axis dom.ci) sep.symm,
    z₂.realized wi sep.symm,z₃.realized wo sep,
    z₄.realized (weak_cross_exterior o i oo ax dom.co) sep,recovered⟩,geom⟩
