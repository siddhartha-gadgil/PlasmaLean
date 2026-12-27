/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActiveResponse
public import PlasmaLean.Design.CircularMovingGraphActiveWindows
public import PlasmaLean.Design.CircularMovingOrbitModelMetric

/-! # Regular dependence of the three regional solutions on boundary displacement -/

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
open scoped ShapeCoefficient ContDiff

variable {D : SurfacePair →ₗ[ℝ] (Space → Space)} {i o : CurvedFace}
    {L : Set Space}


/-- One pair of angular actions and a single coefficient model serve all three regions. -/
theorem ShiftEnergy.regular_stack (h : ShiftEnergy i o 19 D L)
    (cp : IsCompact L) (c : ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {F G H : Space → Space}
    (cf : Reference19 (closure (core i.R i.z)) L F)
    (cg : Reference19 (closure (core o.R o.z \ core i.R i.z)) L G)
    (ch : Reference19 (closure (core o.R o.z)ᶜ) L H)
    (mf : MemLp F 2 (volume.restrict (core i.R i.z ∩ L)))
    (mg : MemLp G 2 (volume.restrict ((core o.R o.z \ core i.R i.z) ∩ L)))
    (mh : MemLp H 2 (volume.restrict ((core o.R o.z)ᶜ ∩ L)))
    {f g j : SurfacePair → (Space → Space) → ℝ}
    (rf : Responds D (core i.R i.z) F f)
    (rg : Responds D (core o.R o.z \ core i.R i.z) G g)
    (rh : Responds D (core o.R o.z)ᶜ H j) :
    RegularResponse D (core i.R i.z) F i ∧
    RegularResponse D (core o.R o.z \ core i.R i.z) G i ∧
    RegularResponse D (core o.R o.z \ core i.R i.z) G o ∧
    RegularResponse D (core o.R o.z)ᶜ H o := by
  have u (k : FaceMode) : |angularRate k (1,0)| ≤ R k 0 := by
    simp [angularRate,R]
    linarith [abs_nonneg (k.2 : ℝ)]
  have v (k : FaceMode) : |angularRate k (0,1)| ≤ R k 0 := by
    simp [angularRate,R]
    linarith [abs_nonneg (k.1 : ℝ)]
  obtain ⟨P,pi,po,fp,ep⟩ := h.2 (1,0) (1,0) u u
  obtain ⟨Q,qi,qo,fq,eq⟩ := h.2 (0,1) (0,1) v v
  obtain ⟨M,S,V,cm,nz,cs,s,sf,sg,sh,cv,cov,off⟩ := active_windows i o oi oo nest cp pi po qi qo
  obtain ⟨Y,_,_,_,J,m⟩ := matrix_model cp cv P Q
  obtain ⟨A,ca,az,ea⟩ := m.metric_difference D c fix
    (fun t x hx => h.1 t x (Set.disjoint_left.mp off hx)) ep eq
  have cover (T : Set Space) : (T ∩ L) \ S ⊆ V :=
    fun _ a => cov ⟨a.1.2,a.2⟩
  have ui : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have uo : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have ms := uo.measurableSet.diff ui.measurableSet
  exact ⟨active_response D pi qi ui.measurableSet pi.core_image cm qi.core_image nz cs s sf
      (cover _) fp fq fix rf cf mf m A ca az ea,
    active_response D pi qi ms (pi.shell_image po) cm (qi.shell_image qo) nz cs s sg
      (cover _) fp fq fix rg cg mg m A ca az ea,
    active_response D po qo ms (pi.shell_image po) cm (qi.shell_image qo) nz cs s sg
      (cover _) fp fq fix rg cg mg m A ca az ea,
    active_response D po qo uo.measurableSet.compl po.exterior_image cm qo.exterior_image nz cs s sh
      (cover _) fp fq fix rh ch mh m A ca az ea⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
