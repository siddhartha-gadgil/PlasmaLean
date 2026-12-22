/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallGraphSpeed

/-! # Uniform smallness and core transport for normal graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

open PhaseData
namespace CurvedFace

theorem graph_small (i : CurvedFace) {h : Plane → ℝ → ℝ}
    (ch : ContDiff ℝ 1 (Function.uncurry h)) (zero : ∀ q, h q 0 = 0)
    (per : ∀ᶠ s in 𝓝[≠] (0:ℝ), i.Descends (fun q => h q s)) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ q, |h q s| < δ := by
  obtain ⟨_,_,bd⟩ := graph_speed ch zero (half_pos pd)
  filter_upwards [per,bd] with s hs bs q
  obtain ⟨p,hp,e⟩ := i.tube_cell 0 q
  have eq : h p s = h q s := hs p q (by simpa [tube,ray] using e)
  rw [← eq]
  exact (bs p hp).1.trans_lt (half_lt_self pd)

theorem graph_core_image {i : CurvedFace} {R z : ℝ → ℝ → ℝ}
    (ran : range i.toTestFace.map = range (torusMap R z))
    {Φ : Space ≃ₜ Space} (fix : Φ (circle 0) = circle 0) {v : Label}
    (boundary : Φ '' range i.toTestFace.map = range (fun q => i.tube (v q,q))) :
    Φ '' core R z = i.graphCore v := by
  unfold core graphCore
  rw [← ran,← boundary,← Φ.image_compl]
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
