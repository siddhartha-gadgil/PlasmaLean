/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceSelect

/-! # Openness of three-direction detection under trace approximation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
open CoilControl
open scoped Classical
open Matched.Resolved.Onset.Sensor.Collar


open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

open Frequency

open Stress Fields.CylAlgebra

open TraceProduct


namespace Signal


/-- Keep detection on normalized outer traces whenever further
requirements are imposed on a chosen coil family. -/
def Observed (req : CoilRequirement) : CoilRequirement :=
  fun {_} {_} {_} {_ _ X Y} v H => req v H ∧ Active X Y

theorem active_near (i o : CurvedFace) (h : Sees o) :
    NearTraces i o {t | Active (evaluated t.2.2.2.1) (evaluated t.2.2.2.2)} := by
  intro A B C D _ _ c d
  let t : TraceTuple := (0,A,B,C,D)
  let U := fun q : Plane => {v : TraceTuple × Space |
    ⟪v.2,probe (evaluated v.1.2.2.2.1 q) (evaluated v.1.2.2.2.2 q)⟫ ≠ 0}
  have oU (q) : IsOpen (U q) := by
    have a : Continuous (fun v : TraceTuple × Space => evaluated v.1.2.2.2.1 q) :=
      (vectorEval (s:=18) (by norm_num) q).continuous.comp continuous_fst.snd.snd.snd.fst
    have b : Continuous (fun v : TraceTuple × Space => evaluated v.1.2.2.2.2 q) :=
      (vectorEval (s:=18) (by norm_num) q).continuous.comp continuous_fst.snd.snd.snd.snd
    have f := b.sub a
    exact isOpen_ne_fun (continuous_snd.inner
      (((f.norm.pow 2).smul b).sub ((f.inner (𝕜:=ℝ) b).smul f))) continuous_const
  have sub : {t} ×ˢ sphere (0:Space) 1 ⊆ ⋃ q, U q := by
    rintro ⟨x,e⟩ ⟨hx,u⟩
    change x = t at hx
    subst x
    obtain ⟨q,a⟩ := h e (mem_sphere_zero_iff_norm.mp u)
    apply mem_iUnion.mpr
    refine ⟨q,?_⟩
    change ⟪e,probe (evaluated C q) (evaluated D q)⟫ ≠ 0
    rwa [c,d]
  obtain ⟨V,W,l,_,s,w,j⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0:Space) 1) (isOpen_iUnion oU) sub
  refine mem_of_superset (l.mem_nhds (s (mem_singleton t))) ?_
  intro v g e n
  exact mem_iUnion.mp (j (show (v,e) ∈ V ×ˢ W from ⟨g,w (mem_sphere_zero_iff_norm.mpr n)⟩))

end Signal

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
