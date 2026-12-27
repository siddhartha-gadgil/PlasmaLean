/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallWork
public import PlasmaLean.Design.CircularMovingGraphReferenceExistence

/-! # A reference estimate with separate curvature weights -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace

/-- The constants on each face can be fixed independently. The half
order bound may depend on the chosen annulus and outer collar. -/
def WallGap (m : CurvedFace → ℝ → ℝ) (i o : CurvedFace) (l : ℝ) : Prop :=
  o.Outward (core o.R o.z) → closure (core i.R i.z) ⊆ core o.R o.z →
  IsCompact (closure (core o.R o.z)) →
  ∃ (V : Set Space) (H : ℝ), IsOpen V ∧ range o.toTestFace.map ⊆ V ∧ 0 < H ∧
  ∀ (D : Set Space), D ⊆ (core o.R o.z)ᶜ → MeasurableSet D →
    IsCompact (closure D) → closure D ⊆ V →
    ∀ (f g : Plane → ℝ) (R : ℝ), LoadBounds i o f g l R D →
      (1+m i l) * weightedRow i f f + (1+m o l) * weightedRow o g g ≤ R/24 ∧
      i.loadHalf f + o.loadHalf g ≤ H*R

theorem narrow_wall (m : CurvedFace → ℝ → ℝ) (pm : ∀ i l, 0 < l → 0 < m i l) :
    ByNarrowing (WallGap m) := by
  intro i l oi pl
  obtain ⟨ε,pe,inner⟩ := i.loadTolerance pl
    (show 0 < 6*(1+m i l) from mul_pos (by norm_num) (add_pos one_pos (pm i l pl)))
  obtain ⟨W,ow,sub,near⟩ := i.loadGap oi pe
  refine ⟨W,ow,sub,?_⟩
  intro o inc out nest cp
  have cube : IsCompact (closure (middleDomain i o)) :=
    cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have openCore := i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn
    (circle 0)
  have mid : closure (middleDomain i o) ⊆ W :=
    (closure_minimal (show middleDomain i o ⊆ closure (core o.R o.z) \ core i.R i.z
      from fun _ h => ⟨subset_closure h.1,h.2⟩) (isClosed_closure.sdiff openCore)).trans inc
  obtain ⟨τ,pt,outer⟩ := o.loadTolerance pl
    (show 0 < 6*(1+m o l) from mul_pos (by norm_num) (add_pos one_pos (pm o l pl)))
  obtain ⟨V,K,B,op,sv,pk,pb,est⟩ := near o out nest cube mid τ pt
  refine ⟨V,(K+B)*normalizeCost l 1,op,sv,by unfold normalizeCost; positivity,?_⟩
  intro D sd md cd vd f g R test
  obtain ⟨a,b⟩ := est D sd md cd vd f g l R pl test
  constructor
  · linarith only [inner f R test.inner a.1,outer g R test.outer b.1]
  · exact (add_le_add a.2.1 b.2.1).trans_eq (by unfold normalizeCost; ring)

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
