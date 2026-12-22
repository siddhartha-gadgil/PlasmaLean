/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallShellDiv

/-! # Weak divergence in the reference vacuum shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open PhaseData Stress

theorem CurvedFace.reference_div (i : CurvedFace) {R z : ℝ → ℝ → ℝ}
    {U : Set Space} {Y : Space → Space} (o : i.Outward (core i.R i.z))
    (wall : WallShell i.toClockFace U R z) (emb : EmbeddedTorus R z)
    (dis : Disjoint (range (torusMap R z)) (closure (core i.R i.z)))
    (vac : VacuumField U Y) (ti : TangentTrace i.R i.z Y) (to' : TangentTrace R z Y) :
    ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ y in closure (core R z) \ core i.R i.z, fderiv ℝ ψ y (Y y)) = 0 := by
  have oi : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have oo : IsOpen (core R z) :=
    emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have ci : IsCompact (closure (core i.R i.z)) :=
    wall.compact.of_isClosed_subset isClosed_closure (wall.nested.trans subset_closure)
  have bound : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq o]
    exact subset_union_right
  refine shell_div i.emb emb oi oo ci wall.compact wall.nested ?_ ?_ vac.isOpen wall.shell
    (vac.contDiffOn.of_le (by norm_num)) vac.div_eq_zero ti to'
  · exact fun _ h => ⟨subset_closure (wall.nested (bound h)),disjoint_left.mp i.core_off.symm h⟩
  · intro x hx
    refine ⟨?_,fun h => disjoint_left.mp dis hx (subset_closure h)⟩
    obtain ⟨e,_,eq,coreEq,_⟩ := wall.ambient
    rw [← eq] at hx
    rw [← coreEq,← e.image_closure]
    exact image_mono bound hx

end PlasmaLean.Circular.Construction.Flow.Persist
