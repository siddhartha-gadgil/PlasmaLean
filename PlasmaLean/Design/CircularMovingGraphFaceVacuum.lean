/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMaterialPressure

/-! # Extending local vacuum equations to a boundary face -/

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
open Fields.QSRank AmbientShift CoilControl.Newtonian Newtonian.Smooth
open scoped RealInnerProductSpace

/-- Local vacuum equations extend from a region to a face in its closure.
No regularity is needed away from the interface neighborhood. -/
theorem LocalRegular.face_vacuum {C K U : Set Space} {B : Space → Space}
    (reg : LocalRegular C (interior K) B) (i : CurvedFace)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (near : range i.toTestFace.map ⊆ closure U)
    (vac : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0 ∧ fieldDiv B x = 0) :
    FaceVacuum i B := by
  obtain ⟨O,op,s,c⟩ := reg
  obtain ⟨W,cw,_,m⟩ := cut_regular i.emb.periodicTorus.isCompact_range_torusMap
    op (inc.trans s) le_rfl c
  let D := interior {x | W x = B x} ∩ interior K
  have od : IsOpen D := isOpen_interior.inter isOpen_interior
  have sub : range i.toTestFace.map ⊆ closure (U ∩ D) := fun x hx =>
    od.closure_inter ⟨near hx,mem_interior_iff_mem_nhds.mpr (m x hx),(inc hx).2⟩
  have z (x) (hx : x ∈ U ∩ D) : fieldCurl W x = 0 ∧ fieldDiv W x = 0 := by
    have e : W =ᶠ[𝓝 x] B := mem_interior_iff_mem_nhds.mp hx.2.1
    rw [fieldCurl,fieldDiv,e.fderiv_eq]
    exact vac x ⟨hx.1,hx.2.2⟩
  have cc : Continuous (fieldCurl W) := by
    have da := cw.continuous_fderiv (by norm_num)
    unfold fieldCurl curlOp
    fun_prop
  have a : EqOn (fieldCurl W) 0 (U ∩ D) := fun x hx => (z x hx).1
  have b : EqOn (fieldDiv W) 0 (U ∩ D) := fun x hx => (z x hx).2
  constructor
  · exact fun q => (c.contDiffAt (op.mem_nhds (s (inc (mem_range_self q))))).differentiableAt
      (by norm_num)
  · intro q
    rw [fieldDiv,← (m (i.toTestFace.map q) (mem_range_self q)).fderiv_eq]
    exact b.closure (continuous_fieldDiv (cw.of_le (by norm_num))) continuous_const
      (sub (mem_range_self q))
  · intro q
    rw [fieldCurl,← (m (i.toTestFace.map q) (mem_range_self q)).fderiv_eq]
    exact a.closure cc continuous_const (sub (mem_range_self q))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
