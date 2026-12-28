/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakKernel
public import TauCeti.MeasureTheory.Measure.Hausdorff

/-! # A quantitative trace gain with no path or mesh dependence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
open Fields MeasureTheory Set Filter Topology Metric Planar Column Sheet MaxwellGroup.Kirchhoff Lateral
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Tail
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

variable {v : ℝ≥0} {γ : ℝ → Space} {t T B d : ℝ} {F : Space × ℝ → ℝ}


/-- The power loss is one third in three spatial dimensions. -/
theorem trace_quantitative (a : LipschitzWith v γ) (p : v < 1)
    (m : Measurable F) (h : ∀ z, F z ∈ Icc 0 B)
    {K : Space → ℝ} (ki : Integrable K) (km : (∫ z, |K z|) = 1)
    {U : Set Space} (fin : volume U ≠ ⊤)
    (inside : ∀ z, K z ≠ 0 → ∀ t ∈ Ioc (0:ℝ) T, ball (γ t+z) t ⊆ U)
    (pt : 0 ≤ T) (pd : 0 < d) (small : (∫ x in U, ∫ s in Ioc (0:ℝ) T, F (x,s)) ≤ d^3) :
    (∫ t in Ioc (0:ℝ) T, filtered K F (γ t) t) ≤
      (T*sphereLaw.real univ*B + (1-(v:ℝ))⁻¹)*d := by
  have g : 0 < 1-(v:ℝ) := sub_pos.mpr (by exact_mod_cast p)
  refine (filtered_cost a p m h ki km fin inside pt pd).2.trans ?_
  unfold traceCost
  apply le_trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left small (inv_nonneg.mpr g.le)) (sq_nonneg d)))
  field_simp
  exact le_of_eq (by ring)

/-- At fixed cap the tolerance precedes every kernel, path and observation
region. No derivative of the phase density or of the path is required. -/
theorem trace_uniform (p : v < 1) (pt : 0 ≤ T) (B : ℝ) {ε : ℝ} (pe : 0 < ε) :
    ∃ η > 0, ∀ {γ : ℝ → Space}, LipschitzWith v γ →
      ∀ {F : Space × ℝ → ℝ}, Measurable F → (∀ z, F z ∈ Icc 0 B) →
      ∀ {K : Space → ℝ}, Integrable K → (∫ z, |K z|) = 1 →
      ∀ {U : Set Space}, volume U ≠ ⊤ →
      (∀ z, K z ≠ 0 → ∀ t ∈ Ioc (0:ℝ) T, ball (γ t+z) t ⊆ U) →
      (∫ x in U, ∫ s in Ioc (0:ℝ) T, F (x,s)) ≤ η →
      (∫ t in Ioc (0:ℝ) T, filtered K F (γ t) t) < ε := by
  let Z := T*sphereLaw.real univ*B + (1-(v:ℝ))⁻¹
  let d := ε/(|Z|+1)
  have pd : 0 < d := by unfold d; positivity
  refine ⟨d^3,by positivity,?_⟩
  intro γ a F m h K ki km U fin inside j
  refine (trace_quantitative a p m h ki km fin inside pt pd j).trans_lt ?_
  have w : d*(|Z|+1) = ε := div_mul_cancel₀ _ (by positivity)
  change Z*d < ε
  linarith only [w,pd,mul_le_mul_of_nonneg_right (le_abs_self Z) pd.le]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Retarded.Timelike
