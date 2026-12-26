/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCascadeCorrection
public import PlasmaLean.Design.CircularMovingConeOrbit
public import PlasmaLean.Design.CircularMovingConeSides

/-! # Low orbit jets on the four sides of the two interfaces -/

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
    {i : CurvedFace} {P Q : AmbientShift} {n : ℕ}

/-- Convert simultaneous H² regularity into the stencil bounds used in the
mixed part of the translated weak equation. -/
theorem CollarH2.jets (h : CollarH2 D U B i n) (mu : MeasurableSet U)
    (side : ∀ q, Cone.Side U (i.toTestFace.map q)) :
    ∀ᶠ t in 𝓝 (0:X), ∀ v : gradientSpace U, WeakCorrection D U B t v →
      ∀ R : AmbientShift, (∀ s, R.move s '' U = U) → ∀ j ≤ n,
        CollarJet R U (range i.toTestFace.map) v j := by
  obtain ⟨K,ck,inc,h⟩ := h
  have cs : IsCompact (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap
  filter_upwards [h] with t ht v sol R inv j hj
  obtain ⟨c,k⟩ := ht v sol R inv j hj
  exact CollarJet.of_window R mu inv v ck cs inc (by rintro _ ⟨q,rfl⟩; exact side q) c k

variable (cp : IsCompact L) (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t y, y ∉ L → D t y = 0) (sp : ∀ t, ContDiff ℝ (↑(n+4 : ℕ)) (D t))
    (op : IsOpen Ω) (cb : ContDiffOn ℝ (↑(n+3 : ℕ)) B Ω)

include cp sm fix sp op cb

omit cp sm fix sp op cb in
private theorem shifts (i : CurvedFace) (e : Plane) : ∃ P : AmbientShift, P.Translates i e := by
  obtain ⟨P,h,_⟩ := i.angular_translation e isClosed_empty (empty_disjoint _)
  exact ⟨P,h⟩

omit cp sm fix sp op cb in
private theorem open_core (i : CurvedFace) : IsOpen (core i.R i.z) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

/-- Cartesian recovery on the inside of the plasma face. -/
theorem core_collar_two (i : CurvedFace) (sub : closure (core i.R i.z) ∩ L ⊆ Ω) :
    CollarH2 D (core i.R i.z) B i n := by
  obtain ⟨P,hp⟩ := shifts i (1,0)
  obtain ⟨Q,hq⟩ := shifts i (0,1)
  exact correction_near_two D cp sm fix sp op cb (open_core i).measurableSet sub hp hq
    hp.core_image hq.core_image

/-- Cartesian recovery on the unbounded exterior side. -/
theorem exterior_collar_two (i : CurvedFace) (sub : (core i.R i.z)ᶜ ∩ L ⊆ Ω) :
    CollarH2 D (core i.R i.z)ᶜ B i n := by
  obtain ⟨P,hp⟩ := shifts i (1,0)
  obtain ⟨Q,hq⟩ := shifts i (0,1)
  exact correction_near_two D cp sm fix sp op cb (open_core i).measurableSet.compl
    (by rwa [(open_core i).isClosed_compl.closure_eq]) hp hq hp.exterior_image hq.exterior_image

/-- Simultaneous shifts give recovery along each of the two shell boundaries. -/
theorem shell_collars_two (i o : CurvedFace)
    (off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map))
    (sub : closure (core o.R o.z \ core i.R i.z) ∩ L ⊆ Ω) :
    CollarH2 D (core o.R o.z \ core i.R i.z) B i n ∧
    CollarH2 D (core o.R o.z \ core i.R i.z) B o n := by
  obtain ⟨P,p,r⟩ := i.shift_pair o off (1,0) (1,0)
  obtain ⟨Q,q,s⟩ := i.shift_pair o off (0,1) (0,1)
  have mu := (open_core o).measurableSet.diff (open_core i).measurableSet
  exact ⟨correction_near_two D cp sm fix sp op cb mu sub p q (p.shell_image r) (q.shell_image s),
    correction_near_two D cp sm fix sp op cb mu sub r s (p.shell_image r) (q.shell_image s)⟩


end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
