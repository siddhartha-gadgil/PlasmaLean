/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakSensor
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailDriven

/-! # Translations of the Lorentz term in the retarded field -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}


def fieldShift (D H : Flight.Field) (y : Space) (s : ℝ) (x : Space) :=
  ‖D.val s (x+y) - D.val s x‖ + ‖H.val s (x+y) - H.val s x‖

theorem force_shift (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (D H : Flight.Field)
    (i : Fin 6) (s : ℝ) (x y p : Space) :
    ‖(Flight.force (m i) (q i) D H s (x+y,p)).2 -
      (Flight.force (m i) (q i) D H s (x,p)).2‖ ≤ ‖q‖ * fieldShift D H y s x := by
  let v := V (m i) p
  simp only [Flight.force,← smul_sub,norm_smul]
  rw [add_sub_add_comm,show cross v (H.val s (x+y)) - cross v (H.val s x) =
    cross v (H.val s (x+y)-H.val s x) from ((crossBilinear v).map_sub _ _).symm]
  refine mul_le_mul (norm_le_pi_norm q i) ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    (norm_nonneg _) (norm_nonneg _)
  exact (norm_cross_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Average.V_bound (pm i) p))

/-- A change of origin cancels the large common field exactly when the
two observations have identical local Lorentz forces. -/
theorem work_shift (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (L S : ℝ) :
    ∃ U ≥ 0, ∀ (D H : Flight.Field) (K K' : Space → ℝ) (y : Space),
      (∀ z, K' (z+y) = K z) → ∀ t s, |t-s| ≤ S → ∀ (w : Ray) (x : Space)
      (a : Species.Momentum), a.2 ∈ closedBall 0 L →
      ‖eval (work m q D H K' t w c (multiplier m b w)) s (x+y,a) -
        eval (work m q D H K t w c (multiplier m b w)) s (x,a)‖ ≤
      |K (x-(t-s) • (w:Space))| * (U * fieldShift D H y s x) := by
  obtain ⟨A,p,j⟩ := normal_bounds pm e cc L
  refine ⟨|S| * (A * ‖q‖),by positivity,?_⟩
  intro D H K K' y h t s st w x a ha
  have eq := h (x-(t-s) • (w:Space))
  rw [show x-(t-s) • (w:Space)+y = x+y-(t-s) • (w:Space) by abel] at eq
  simp only [eval,work,multiplier,eq,← mul_sub,sub_sub_sub_cancel_left,
    ← map_sub,norm_mul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← neg_sub (Flight.force (m a.1) (q a.1) D H s (x+y,a.2)).2, map_neg,abs_neg]
  nth_rw 2 [← Real.norm_eq_abs]
  refine (mul_le_mul (st.trans (le_abs_self _))
    (((fderiv ℝ (normal m b a.1 w) a.2).le_opNorm _).trans
      (mul_le_mul (j _ w _ ha).2.2 (force_shift pm q D H a.1 s x y a.2)
        (norm_nonneg _) p)) (norm_nonneg _) (abs_nonneg _)).trans ?_
  exact le_of_eq (by ring)

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
