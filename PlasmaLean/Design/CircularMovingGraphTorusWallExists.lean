/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphTorusWall
public import PlasmaLean.Design.CircularMovingGraphReferenceExistence

/-! # A bounded absorbing vessel from the constructed reference stack -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.Bath
open PhaseData
/-- The reference outer torus supplies all geometric assumptions for both
the grazing and first-contact arguments. -/
theorem torus_wall_exists :
    ∃ i : CurvedFace, (∀ a b, 0 < i.R a b) ∧
      (core i.R i.z).Nonempty ∧ IsCompact (closure (core i.R i.z)) ∧
      Nonempty (GrazingWall (core i.R i.z)) ∧
      ∃ w : ExitChart (core i.R i.z) i.toTestFace.map wallCell,
        w.Outward (fun q => -i.N q) i.area := by
  obtain ⟨_,_,_,_,i,_,_,_,r,_⟩ := GraphMetric.reference_stack 1 2 1 1 1 1
    one_pos (by norm_num) one_pos one_pos one_pos
  obtain ⟨d,pd,side⟩ := r.oo
  have ne : (core i.R i.z).Nonempty := ⟨_,(side (d/2) ⟨by linarith,by linarith⟩ 0).1⟩
  exact ⟨i,r.po,ne,r.dom.co,torus_grazing i r.oo,torus_exit i r.oo,torus_outward i r.oo⟩

end Persist.Bath
end PlasmaLean.Circular.Construction.Flow
