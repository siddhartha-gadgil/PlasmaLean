/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltQuotient

/-! # A uniform quotient bound on a compact velocity range -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

theorem gap_speed {v z R : ℝ} (a : R < 1) (p : v ∈ Icc (0:ℝ) R)
    (h : z ∈ Icc (-1:ℝ) 1) : v*z ≠ 1 :=
  ne_of_lt ((mul_le_of_le_one_right p.1 h.2).trans_lt (p.2.trans_lt a))

theorem quotient_uniform {R : ℝ} (a : R < 1) (M : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ v ∈ Icc (0:ℝ) R, ∀ z ∈ Icc (-1:ℝ) 1, ∀ u d e : ℝ,
      |u| ≤ M → |d| ≤ M → |e| ≤ M → |quotientTerm v z u d e| ≤ C := by
  let I := Icc (-M) M
  let K := Icc (0:ℝ) R ×ˢ Icc (-1:ℝ) 1 ×ˢ I ×ˢ I ×ˢ I
  let f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun x =>
    quotientTerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have c : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)))
  have b : ContinuousOn f K := by
    intro x hx
    have n := sub_ne_zero.mpr (gap_speed a hx.1 hx.2.1).symm
    apply ContinuousAt.continuousWithinAt
    unfold f quotientTerm quotient
    fun_prop (disch := assumption)
  obtain ⟨C,l⟩ := c.exists_bound_of_continuousOn b
  refine ⟨|C|,abs_nonneg _,?_⟩
  intro v hv z hz u d e hu hd he
  exact (l (v,z,u,d,e) ⟨hv,hz,abs_le.mp hu,abs_le.mp hd,abs_le.mp he⟩).trans
    (le_abs_self _)

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
