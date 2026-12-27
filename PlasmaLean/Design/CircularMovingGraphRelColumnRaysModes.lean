/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRaysWeighted

/-! # Controlling the driven field by all five characteristic components -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Kernel.Local.Reaction Planar
open Average (Spacetime)


variable {T : ℝ} {ψ : ℝ × Space → ℝ} {J : ℝ × ℝ → Space}

def modeTotal (J : ℝ × ℝ → Space) (z : ℝ × ℝ) :=
  ‖Line.driven 1 (fun u => J u 0) z‖ +
  ‖Line.driven (-1) (fun u => J u 0) z‖ +
  ‖Line.driven 1 (fun u => J u 1) z‖ +
  ‖Line.driven (-1) (fun u => J u 1) z‖ +
  ‖Line.driven 0 (fun u => J u 2) z‖

def fieldPair (J : ℝ × ℝ → Space) (z : ℝ × ℝ) :=
  (Line.electric 0 J z,Line.magnetic 0 J z)

theorem fieldPair_le (J : ℝ × ℝ → Space) (z : ℝ × ℝ) :
    ‖fieldPair J z‖ ≤ 2 * modeTotal J z := by
  obtain ⟨a,b,c,d,e,f⟩ := Line.driven_modes J z
  rw [fieldPair,Prod.norm_def,max_le_iff]
  apply modes_bound _ _ _ _ _ f
  all_goals
    simp only [a,b,c,d,e,← Real.norm_eq_abs,modeTotal]
    linarith [norm_nonneg (Line.driven 1 (fun u => J u 0) z),
      norm_nonneg (Line.driven (-1) (fun u => J u 0) z),
      norm_nonneg (Line.driven 1 (fun u => J u 1) z),
      norm_nonneg (Line.driven (-1) (fun u => J u 1) z),
      norm_nonneg (Line.driven 0 (fun u => J u 2) z)]

def Weighs (T : ℝ) (F : ℝ × Space → ℝ) (B : ℝ) :=
  Integrable F (strip T) ∧ (∫ x, F x ∂strip T) ≤ B

theorem Weighs.plus {F G : ℝ × Space → ℝ} {A B : ℝ} (h : Weighs T F A)
    (j : Weighs T G B) : Weighs T (fun x => F x + G x) (A+B) :=
  ⟨h.1.add j.1,(integral_add h.1 j.1).trans_le (add_le_add h.2 j.2)⟩

theorem RayWeight.total (w : RayWeight T ψ) (p : 0 ≤ T)
    (j : ∀ i, Line.Bounded (fun u => J u i)) {M : ℝ}
    (b : ∀ i, (∫ x, weightedRay ψ (fun u => J u i) x ∂strip T) ≤ M) :
    Weighs T (fun x => modeTotal J (projectLine x) * ψ x) (5*(T*M)) := by
  have d (σ : ℝ) (i : Fin 3) (l : |σ| ≤ 1) :
      Weighs T (weightedRay ψ (Line.driven σ (fun u => J u i))) (T*M) :=
    ⟨w.response (j i) σ,(w.driven p (j i) l).trans (mul_le_mul_of_nonneg_left (b i) p)⟩
  have h := ((((d 1 0 (by norm_num)).plus (d (-1) 0 (by norm_num))).plus
    (d 1 1 (by norm_num))).plus (d (-1) 1 (by norm_num))).plus (d 0 2 (by norm_num))
  rw [show 5*(T*M) = T*M+T*M+T*M+T*M+T*M by ring]
  simp only [modeTotal,add_mul]
  exact h

theorem RayWeight.field (w : RayWeight T ψ) (p : 0 ≤ T)
    (j : ∀ i, Line.Bounded (fun u => J u i)) {M : ℝ}
    (b : ∀ i, (∫ x, weightedRay ψ (fun u => J u i) x ∂strip T) ≤ M)
    {Y : Screen} (id : ∀ᵐ x ∂Planar.slab T, Y x = fieldPair J x) :
    Weighs T (fun x => ‖Y (projectLine x)‖ * ψ x) (10*(T*M)) := by
  have d := w.total p j b
  have g := d.1.const_mul 2
  have i : Integrable (fun x => ‖Y (projectLine x)‖ * ψ x) (strip T) := by
    have a : Continuous (fun x => ‖Y (projectLine x)‖ * ψ x) :=
      (Y.continuous.comp projectLine_cont).norm.mul w.cont
    have le : strip T ≤ volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_mono Measure.restrict_le_self le_rfl
    exact (a.integrable_of_hasCompactSupport w.compact.mul_left).mono_measure le
  refine ⟨i,le_trans (integral_mono_ae i g ?_) ?_⟩
  · filter_upwards [line_ae id] with x hx
    change ‖Y (x.1,x.2 2)‖ * ψ x ≤ 2 * _
    rw [hx,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (fieldPair_le J _) (w.pos _)
  rw [integral_const_mul]
  linarith only [d.2]

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
