/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFreeAxis
public import PlasmaLean.Design.CircularWallSmoothLimit

/-! # Setwise preservation of the vacuum wall along smooth motions -/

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

variable {R z : ℝ → ℝ → ℝ} {Φ : ℝ → Space ≃ₜ Space}

theorem wall_axis (h : SmoothPath Φ) (op : IsOpen (core R z))
    (axis : circle 0 ∈ core R z) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), (Φ s).symm (circle 0) ∈ core R z := by
  have c : Continuous (fun s => (Φ s).symm (circle 0)) :=
    h.backward.continuous.comp (continuous_id.prodMk continuous_const)
  have e : (Φ 0).symm (circle 0) = circle 0 := (Φ 0).symm_apply_eq.mpr (h.start _).symm
  exact (c.continuousAt.eventually (op.mem_nhds (show (Φ 0).symm (circle 0) ∈
    core R z from e.symm ▸ axis))).filter_mono nhdsWithin_le_nhds

theorem wall_core_of_mem (e : Space ≃ₜ Space) (axis : e.symm (circle 0) ∈ core R z)
    (fixed : e '' range (torusMap R z) = range (torusMap R z)) :
    e '' core R z = core R z := by
  change e.symm (circle 0) ∈ pathComponentIn (range (torusMap R z))ᶜ (circle 0) at axis
  unfold core
  calc
    _ = pathComponentIn (e '' (range (torusMap R z))ᶜ) (circle 0) := by
      rw [← pathComponentIn_congr axis]
      apply Subset.antisymm
      · rintro _ ⟨x,hx,rfl⟩
        have m := JoinedIn.map hx e.continuous.continuousOn
        rwa [Homeomorph.apply_symm_apply] at m
      · intro x hx
        refine ⟨e.symm x,?_,e.apply_symm_apply _⟩
        have m := JoinedIn.map hx e.symm.continuous.continuousOn
        rwa [Set.image_image, show (fun x => e.symm (e x)) = id by funext y; simp,
          Set.image_id] at m
    _ = _ := by rw [e.image_compl,fixed]

theorem wall_core (h : SmoothPath Φ) (op : IsOpen (core R z))
    (fix : ∀ᶠ s in 𝓝[≠] (0:ℝ), Φ s '' range (torusMap R z) = range (torusMap R z)) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Φ s '' core R z = core R z := by
  rcases (core R z).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · simp [empty]
  have axis : circle 0 ∈ core R z :=
    (show JoinedIn (range (torusMap R z))ᶜ (circle 0) x from hx).trans (JoinedIn.symm hx)
  filter_upwards [wall_axis h op axis,fix] with s hs fs
  exact wall_core_of_mem _ hs fs

end Persist

end PlasmaLean.Circular.Construction.Flow
