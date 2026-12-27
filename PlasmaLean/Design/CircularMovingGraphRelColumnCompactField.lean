/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCompactRay

/-! # Uniform bounds for the pair of stopped fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Column
open Planar.Line
open Metric

abbrev Modes := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev FieldsPair := Space × Space

def recover : Modes →L[ℝ] FieldsPair := LinearMap.toContinuousLinearMap {
  toFun := fun x =>
    (recoverE x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2,
     recoverB x.1 x.2.1 x.2.2.1 x.2.2.2.1)
  map_add' := by
    intros
    apply Prod.ext <;> ext i <;> fin_cases i <;> simp [recoverE,recoverB] <;> ring
  map_smul' := by
    intros
    apply Prod.ext <;> ext i <;> fin_cases i <;> simp [recoverE,recoverB] <;> ring }

def stopPoint (t : ℝ) (z : ℝ × ℝ) := (min t (max 0 z.1),z.2)

def stopField (J : ℝ × ℝ → Space) (t : ℝ) (z : ℝ × ℝ) : FieldsPair :=
  (electric 0 J (stopPoint t z),magnetic 0 J (stopPoint t z))

def fieldLip (A B : ℝ) := ‖recover‖₊ * (A+B*2).toNNReal

theorem stop_lip (t : ℝ) : LipschitzWith 1 (stopPoint t) := by
  have f : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ) := LipschitzWith.of_dist_le_mul (by intro x y; simp [Prod.dist_eq])
  have g : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ) := LipschitzWith.of_dist_le_mul (by intro x y; simp [Prod.dist_eq])
  have c : LipschitzWith 1 (fun z : ℝ × ℝ => min t (max 0 z.1)) := by
    simpa using ((LipschitzWith.const t).min ((LipschitzWith.const 0).max
      f))
  simpa using! c.prodMk g

theorem stop_eq {t : ℝ} {z : ℝ × ℝ} (h : z.1 ∈ Icc 0 t) : stopPoint t z = z := by
  simp [stopPoint,max_eq_right h.1,min_eq_right h.2]

variable {J : ℝ × ℝ → Space} {t A B : ℝ}

theorem Prefix.lip (p : Prefix J t A B) (pt : 0 ≤ t) (pa : 0 ≤ A) (pb : 0 ≤ B) :
    LipschitzWith (fieldLip A B) (stopField J t) := by
  have h (z : ℝ × ℝ) : (stopPoint t z).1 ∈ Icc 0 t :=
    ⟨le_min pt (le_max_left _ _),min_le_left _ _⟩
  have l (σ : ℝ) (j : Fin 3) (w : Mode σ j) :
      LipschitzWith (A+B*2).toNNReal (fun z => driven σ (fun y => J y j) (stopPoint t z)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.coe_toNNReal _ (by positivity)]
    exact (p.mode_bound pa pb w _ _ (h x) (h y)).trans (mul_le_mul_of_nonneg_left
      (by simpa using (stop_lip t).dist_le_mul x y) (by positivity))
  have a := (l 1 0 (.inl (by norm_num))).prodMk ((l (-1) 0 (.inl (by norm_num))).prodMk
    ((l 1 1 (.inl (by norm_num))).prodMk ((l (-1) 1 (.inl (by norm_num))).prodMk
      (l 0 2 (.inr ⟨rfl,rfl⟩)))))
  simp only [max_self] at a
  have e := recover.lipschitzWith.comp a
  unfold stopField
  simpa [electric,magnetic,p₀,p₁,m₀,m₁,Planar.Line.normal,mode,recover,Function.comp_def,
    fieldLip] using e

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
