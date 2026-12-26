/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphNormalCollar

/-! # Cartesian derivatives of the graph correction in all three regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

namespace GraphMetric

open AmbientShift PhaseData

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) {U L Ω : Set Space} {B : Space → Space}
    {i : CurvedFace} {P Q : AmbientShift}

/-- On a fixed compact neighborhood of the face, each component of every weak
correction has all directional weak derivatives in L² up to the boundary. -/
def CollarH1 (U : Set Space) (B : Space → Space) (i : CurvedFace) : Prop :=
  ∃ K : Set Space, IsCompact K ∧ range i.toTestFace.map ⊆ interior K ∧
    ∀ᶠ t in 𝓝 (0:X), ∀ v : gradientSpace U, WeakCorrection D U B t v →
      ∀ e T : Space, EnergyDerivative (U ∩ K) (fun x => ⟪e,v.val x⟫) T

variable (cp : IsCompact L) (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0) (sp : ∀ t, ContDiff ℝ 3 (D t))
    (op : IsOpen Ω) (cb : ContDiffOn ℝ 1 B Ω)

include cp sm fix sp op cb

/-- Two invariant angular shifts suffice for Cartesian recovery. -/
theorem correction_collar (mu : MeasurableSet U) (sub : closure U ∩ L ⊆ Ω)
    (hp : P.Translates i (1,0)) (hq : Q.Translates i (0,1))
    (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U) :
    CollarH1 D U B i := by
  obtain ⟨K,ck,inc,b⟩ := frame_near D cp sm fix hp hq
  refine ⟨K,ck,inc,?_⟩
  filter_upwards [b,metric_spatial D cp sm fix 2,
    correction_derivatives D cp sm fix mu op sub cb] with t nz reg deriv v sol e T
  have ca : ContDiff ℝ 2 (metric D t) := by
    simpa using reg (by norm_num; exact sp t)
  obtain ⟨dx,dy,dz⟩ := deriv v sol P Q inv inq T
  exact invert_conormal P Q mu ck ca (fun x hx => (nz x hx).ne') dx dy dz e

omit cp sm fix sp op cb in
private theorem shifts (i : CurvedFace) (e : Plane) : ∃ P : AmbientShift, P.Translates i e := by
  obtain ⟨P,h,_⟩ := i.angular_translation e isClosed_empty (empty_disjoint _)
  exact ⟨P,h⟩

omit cp sm fix sp op cb in
private theorem open_core (i : CurvedFace) : IsOpen (core i.R i.z) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

/-- Cartesian recovery on the inside of the plasma face. -/
theorem core_collar (i : CurvedFace) (sub : closure (core i.R i.z) ∩ L ⊆ Ω) :
    CollarH1 D (core i.R i.z) B i := by
  obtain ⟨P,hp⟩ := shifts i (1,0)
  obtain ⟨Q,hq⟩ := shifts i (0,1)
  exact correction_collar D cp sm fix sp op cb (open_core i).measurableSet sub hp hq
    hp.core_image hq.core_image

/-- Cartesian recovery on the unbounded exterior side. -/
theorem exterior_collar (i : CurvedFace) (sub : (core i.R i.z)ᶜ ∩ L ⊆ Ω) :
    CollarH1 D (core i.R i.z)ᶜ B i := by
  obtain ⟨P,hp⟩ := shifts i (1,0)
  obtain ⟨Q,hq⟩ := shifts i (0,1)
  exact correction_collar D cp sm fix sp op cb (open_core i).measurableSet.compl
    (by rwa [(open_core i).isClosed_compl.closure_eq]) hp hq hp.exterior_image hq.exterior_image

/-- Simultaneous shifts give recovery along each of the two shell boundaries. -/
theorem shell_collars (i o : CurvedFace)
    (off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map))
    (sub : closure (core o.R o.z \ core i.R i.z) ∩ L ⊆ Ω) :
    CollarH1 D (core o.R o.z \ core i.R i.z) B i ∧
    CollarH1 D (core o.R o.z \ core i.R i.z) B o := by
  obtain ⟨P,p,r⟩ := i.shift_pair o off (1,0) (1,0)
  obtain ⟨Q,q,s⟩ := i.shift_pair o off (0,1) (0,1)
  have mu := (open_core o).measurableSet.diff (open_core i).measurableSet
  exact ⟨correction_collar D cp sm fix sp op cb mu sub p q (p.shell_image r) (q.shell_image s),
    correction_collar D cp sm fix sp op cb mu sub r s (p.shell_image r) (q.shell_image s)⟩

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
