/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphGasFloorMoment
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # A principal-axis box for a finite velocity measure -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Serre
open Fields Set MeasureTheory Matrix
open scoped ENNReal RealInnerProductSpace

variable {μ : Measure Space} [IsFiniteMeasure μ] {ρ : ℝ}

theorem slab (p : 0 < ρ) (g : Space → ℝ)
    (i : Integrable (fun v => g v ^ 2) μ) :
    μ.real {v | Real.sqrt (6*(∫ v, g v ^ 2 ∂μ)/ρ) < |g v|} ≤ ρ/6 := by
  let a := ∫ v, g v ^ 2 ∂μ
  have h : 0 ≤ (fun v => g v ^ 2) := fun v => sq_nonneg _
  have b : 0 ≤ a := integral_nonneg h
  rcases b.eq_or_lt with e|e
  · have z := (integral_eq_zero_iff_of_nonneg h i).mp e.symm
    have n : μ {v | Real.sqrt (6*a/ρ) < |g v|} = 0 := by
      apply measure_mono_null _ (ae_iff.mp z)
      intro v hv
      change Real.sqrt (6*a/ρ) < |g v| at hv
      have q : g v ≠ 0 := abs_pos.mp ((Real.sqrt_nonneg _).trans_lt hv)
      exact pow_ne_zero _ q
    rw [measureReal_def,n,ENNReal.toReal_zero]
    positivity
  let d := 6*a/ρ
  have pd : 0 < d := by unfold d; positivity
  have m := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h) i d
  apply le_trans (b:=μ.real {v | d ≤ g v ^ 2})
  · refine measureReal_mono ?_
    intro v hv
    change Real.sqrt d < |g v| at hv
    change d ≤ g v ^ 2
    nlinarith [Real.sq_sqrt pd.le,Real.sqrt_nonneg d,sq_abs (g v)]
  apply (mul_le_mul_iff_right₀ pd).mp
  convert m using 1
  change d*(ρ/6) = a
  unfold d
  field_simp

/-- The cap is needed only on measurable bounded-volume test sets. -/
def Cap (μ : Measure Space) (F : ℝ) : Prop :=
  ∀ A : Set Space, MeasurableSet A → volume A ≠ ⊤ → μ.real A ≤ F * volume.real A

theorem box {F : ℝ} (cap : Cap μ F) (p : 0 < μ.real univ)
    (y : Space → Fin 3 → ℝ) (mp : MeasurePreserving y volume volume)
    (a : Fin 3 → ℝ) (i : ∀ j, Integrable (fun v => (y v j-a j)^2) μ) :
    (μ.real univ)^5 ≤ 55296*F^2*(∏ j, ∫ v, (y v j-a j)^2 ∂μ) := by
  let r := μ.real univ
  let l := fun j => ∫ v, (y v j-a j)^2 ∂μ
  let d := fun j => Real.sqrt (6*l j/r)
  let B := Icc (a-d) (a+d)
  let A := y ⁻¹' B
  let E := fun j => {v | d j < |y v j-a j|}
  have m : MeasurableSet B := measurableSet_Icc
  have ma := mp.measurable m
  have u : Aᶜ ⊆ ⋃ j, E j := by
    intro v hv
    by_contra h
    have k (j) : |y v j-a j| ≤ d j := le_of_not_gt
      (fun t => h (mem_iUnion.mpr ⟨j,t⟩))
    exact hv ⟨fun j => by simp only [Pi.sub_apply]; linarith [(abs_le.mp (k j)).1],
      fun j => by simp only [Pi.add_apply]; linarith [(abs_le.mp (k j)).2]⟩
  have e := (measureReal_mono (μ:=μ) u).trans ((measureReal_iUnion_fintype_le E).trans
    (Finset.sum_le_sum (fun j _ => slab p (fun v => y v j-a j) (i j))))
  rw [measureReal_compl ma] at e
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e
  have low : r/2 ≤ μ.real A := by unfold r A; linarith
  have v : volume A = volume B := mp.measure_preimage m.nullMeasurableSet
  have c := low.trans (cap A ma (by rw [v]; exact isCompact_Icc.measure_lt_top.ne))
  rw [measureReal_def,v,Real.volume_Icc_pi,ENNReal.toReal_prod] at c
  have eq (j) : (ENNReal.ofReal ((a+d) j-(a-d) j)).toReal = 2*d j := by
    simp only [Pi.add_apply,Pi.sub_apply]
    rw [show a j+d j-(a j-d j) = 2*d j by ring,ENNReal.toReal_ofReal (by unfold d; positivity)]
  simp_rw [eq] at c
  have z := pow_le_pow_left₀ (show 0 ≤ r/2 by unfold r; positivity) c 2
  rw [mul_pow,← Finset.prod_pow] at z
  have sq (j) : (2*d j)^2 = 24/r*l j := by
    have hl : 0 ≤ l j := integral_nonneg (fun _ => sq_nonneg _)
    unfold d
    rw [mul_pow,Real.sq_sqrt (by unfold r; positivity)]
    ring
  simp_rw [sq,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at z
  change r^5 ≤ 55296*F^2*∏ j, l j
  have pr : 0 < r := p
  field_simp at z
  linarith

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Serre
