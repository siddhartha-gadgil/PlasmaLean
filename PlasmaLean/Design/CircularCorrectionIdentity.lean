/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularRotationScaled


/-! # Cancellation of the two cohomological corrections in a moving frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Real PlasmaLean.Circular.CoilControl.Newton

theorem corrected_defect (P : Angles → Angles) (x y : Angles)
    (D A B : Angles →L[ℂ] Angles) (f g T ξ η ξ' η' m : ℂ) (e₁ e₂ rem : Angles)
    (defect : P x - y = B (f,g)) (col₁ : D (A (1,0)) = B (1,0) + e₁)
    (col₂ : D (A (0,1)) = B (T,1) + e₂)
    (taylor : P (x + A (ξ,η)) = P x + D (A (ξ,η)) + rem)
    (dx : ξ' - ξ = f + T*η) (dy : η' - η = g - m) :
    P (x + A (ξ,η)) - (y + B (ξ',η')) = m • B (0,1) + (ξ • e₁ + η • e₂ + rem) := by
  have split : D (A (ξ,η)) = ξ • (B (1,0) + e₁) + η • (B (T,1) + e₂) := by
    rw [← col₁,← col₂,← map_smul D,← map_smul D,← map_add,← map_smul A,← map_smul A,← map_add]
    simp
  have scalar : (f,g) + ξ • ((1,0) : Angles) + η • ((T,1) : Angles) - (ξ',η') =
      m • ((0,1) : Angles) := by
    rw [sub_eq_iff_eq_add.mp dx,sub_eq_iff_eq_add.mp dy]
    apply Prod.ext <;> simp
    ring
  have linear := congrArg B scalar
  rw [map_sub,map_add,map_add,map_smul,map_smul,map_smul] at linear
  rw [taylor,split,sub_eq_iff_eq_add.mp defect,smul_add,smul_add,← linear]
  abel

end PlasmaLean.Circular.Construction.Flow.RotationSeries
