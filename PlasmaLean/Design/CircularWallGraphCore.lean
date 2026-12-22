/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallExtendBoth

/-! # Intrinsic cores bounded by the new graphs -/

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
namespace CurvedFace

def graphCore (i : CurvedFace) (v : Label) :=
  pathComponentIn (range (fun q => i.tube (v q,q)))ᶜ (circle 0)

theorem graph_image {R z : ℝ → ℝ → ℝ} {i : CurvedFace} {v : Label}
    (ran : range i.toTestFace.map = range (torusMap R z))
    {Φ : Space ≃ₜ Space} (fix : Φ (circle 0) = circle 0)
    (move : ∀ q, Φ (i.toTestFace.map q) = i.tube (v q,q)) :
    Φ '' range (torusMap R z) = range (fun q => i.tube (v q,q)) ∧
    Φ '' core R z = i.graphCore v := by
  have eq : Φ '' range (torusMap R z) = range (fun q => i.tube (v q,q)) := by
    rw [← ran,← range_comp,show Φ ∘ i.toTestFace.map = fun q => i.tube (v q,q) from funext move]
  refine ⟨eq,?_⟩
  unfold core graphCore
  rw [← eq,← Φ.image_compl]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have m := JoinedIn.map hx Φ.continuous.continuousOn
    rwa [fix] at m
  · intro x hx
    refine ⟨Φ.symm x,?_,Φ.apply_symm_apply _⟩
    have m := JoinedIn.map hx Φ.symm.continuous.continuousOn
    rwa [← fix,Homeomorph.symm_apply_apply,Set.image_image,
      show (fun x => Φ.symm (Φ x)) = id by funext y; simp,Set.image_id] at m

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
