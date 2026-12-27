/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceGenerator

/-! # Local source bounds for the spatial cone law -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {φ χ : Weight}

open Spatial

theorem uniform_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : Fin 6 → X → ℝ} (hw : ∀ i, ContDiff ℝ 1 (w i))
    (kw : ∀ i, HasCompactSupport (w i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x, ‖fderiv ℝ (w i) x‖ ≤ C := by
  choose J b using fun i => ((kw i).fderiv ℝ).exists_bound_of_continuous
    ((hw i).continuous_fderiv one_ne_zero)
  exact ⟨∑ i, |J i|,by positivity, fun i x => (b i x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f:=fun i => |J i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))⟩

theorem uniform_force (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (D H : Flight.Field) (t : ℝ) (x : Space),
      ‖D.val t x‖ ≤ A → ‖H.val t x‖ ≤ A → ∀ i y,
      ‖Flight.force (m i) (q i) D H t (x,y)‖ ≤ C := by
  refine ⟨max 1 ((∑ i, ‖q i‖)*(A+A)),le_max_left _ _,?_⟩
  intro D H t x l r i y
  have u := (Retarded.sublight (pm i) y).le
  rw [Flight.force,Prod.norm_def,norm_smul]
  apply max_le_max u
  refine mul_le_mul (Finset.single_le_sum (f:=fun i => ‖q i‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) ?_ (norm_nonneg _) (by positivity)
  exact (norm_add_le _ _).trans (add_le_add l ((norm_cross_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) u).trans r)))

theorem uniform_stream (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (A : ℝ)
    (c : ∀ i, ContDiff ℝ 1 (χ i)) (s : ∀ i, HasCompactSupport (χ i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D H : Flight.Field) (t : ℝ) (x : Space),
      ‖D.val t x‖ ≤ A → ‖H.val t x‖ ≤ A → ∀ z,
      |eval (stream m q D H χ) t (x,z)| ≤ C := by
  obtain ⟨J,j,d⟩ := uniform_deriv c s
  obtain ⟨B,b,l⟩ := uniform_force pm q A
  have nb : 0 ≤ B := zero_le_one.trans b
  refine ⟨J*B,by positivity,?_⟩
  intro D H t x a h z
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ (χ z.1) (t,x,z.2)).le_opNorm _).trans
    (mul_le_mul (d _ _) ?_ (norm_nonneg _) j)
  rw [Prod.norm_def,norm_one]
  exact max_le b (l D H t x a h _ _)

theorem uniform_kick (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (A : ℝ)
    {w : Fin 6 → Space → ℝ} (c : ∀ i, ContDiff ℝ 1 (w i))
    (s : ∀ i, HasCompactSupport (w i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D H : Flight.Field) (t : ℝ) (x : Space),
      ‖D.val t x‖ ≤ A → ‖H.val t x‖ ≤ A → ∀ z,
      |Spatial.kick m q D H w t (x,z)| ≤ C := by
  obtain ⟨J,j,d⟩ := uniform_deriv c s
  obtain ⟨B,b,l⟩ := uniform_force pm q A
  have nb : 0 ≤ B := zero_le_one.trans b
  refine ⟨J*B,by positivity,?_⟩
  intro D H t x a h z
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ (w z.1) z.2).le_opNorm _).trans
    (mul_le_mul (d _ _) ((norm_snd_le _).trans (l D H t x a h _ _)) (norm_nonneg _) j)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
