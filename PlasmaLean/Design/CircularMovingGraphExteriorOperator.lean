/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphActiveOperator
public import PlasmaLean.Design.CircularMovingGraphActiveWindows
public import PlasmaLean.Design.CircularMovingOrbitModelMetric

/-! # Exterior response for a common space of incident fields -/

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


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
theorem ShiftEnergy.exterior_operator (h : ShiftEnergy i o 19 D L)
    (cp : IsCompact L) (c : ContDiff ℝ 15 (fun p : SurfacePair × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (F : G → Space → Space)
    (reg : ∀ w, Reference19 (core o.R o.z)ᶜ L (F w))
    (mem : ∀ w, MemLp (F w) 2 (volume.restrict ((core o.R o.z)ᶜ ∩ L)))
    (H : G →L[ℝ] ShellL2 (core o.R o.z)ᶜ)
    (rep : ∀ w, H w = (graphLoad_mem cp (mem w)).toLp (L.indicator (F w))) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (J : W →L[ℝ] gradientSpace (core o.R o.z)ᶜ) (v : SurfacePair → G →L[ℝ] W),
      (∀ z, SharpCoordinates o (J z)) ∧ ContDiffAt ℝ 1 v 0 ∧ v 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0:SurfacePair), ∀ w u,
        WeakCorrection D (core o.R o.z)ᶜ (F w) p u ↔ u = J (v p w) := by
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
  have uo : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  exact active_operator D po qo uo.measurableSet.compl po.exterior_image cm qo.exterior_image
    nz cs s sh (cover _) fp fq fix F (by rw [uo.isClosed_compl.closure_eq]; exact reg)
    mem H m rep A ca az ea

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
