/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilPassage

/-! # Adding a period variation to the shape derivative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open ContinuousLinearMap

theorem augment_fredholm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {L : X →L[ℝ] Y} (fred : L.IsFredholm) (P : ℝ →L[ℝ] Y) : (L.coprod P).IsFredholm := by
  let a := ContinuousLinearMap.fst ℝ X ℝ
  let b := ContinuousLinearMap.snd ℝ X ℝ
  let i := ContinuousLinearMap.inl ℝ X ℝ
  let j := ContinuousLinearMap.inr ℝ X ℝ
  have hb : b.toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_isNoetherian_rng
  have ha : a.IsFredholm := by
    apply IsFredholm.of_isQuasiInverse (v := i)
    constructor
    · apply LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mpr
      have e : i.toLinearMap.comp a.toLinearMap - LinearMap.id =
          -(j.toLinearMap.comp b.toLinearMap) := by
        ext x <;> simp [a,b,i,j]
      rw [e]
      exact (hb.comp_left _).neg
    · have eq : a.toLinearMap.comp i.toLinearMap = LinearMap.id := rfl
      unfold LinearMap.IsRightQuasiInverse
      rw [eq]
  exact (fred.comp ha).add_hasFiniteRange (v := P.comp b) (hb.comp_left P.toLinearMap)

end PlasmaLean.Circular.CoilControl
