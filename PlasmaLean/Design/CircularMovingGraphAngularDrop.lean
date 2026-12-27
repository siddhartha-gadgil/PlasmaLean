/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAngularPinsker

/-! # Entropy drop for the six-rotation angular velocity kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Ω : Type*}

/-- Average of the densities after the six signed rotations. -/
def angularMix (f : Turn → Ω → ℝ) (x : Ω) := (∑ k, f k x)/6

private theorem mix_pos {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x) (x : Ω) :
    0 ≤ angularMix f x := div_nonneg (Finset.sum_nonneg fun k _ => pf k x) (by norm_num)

private theorem mix_ac {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x) (k : Turn) (x : Ω)
    (z : angularMix f x = 0) : f k x = 0 := by
  have b := Finset.single_le_sum (f := fun j => f j x) (fun j _ => pf j x)
    (Finset.mem_univ k)
  unfold angularMix at z
  linarith [pf k x]

/-- The entropy gap of averaging equals the mean divergence to the mixture. -/
theorem angular_gap {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x) (x : Ω) :
    ∑ k, entropy (f k x) (angularMix f x) =
    ∑ k, entropy (f k x) 1 - 6 * entropy (angularMix f x) 1 := by
  have e (k : Turn) : entropy (f k x) (angularMix f x) =
      entropy (f k x) 1 - f k x * Real.log (angularMix f x) - 1 + angularMix f x := by
    unfold entropy
    by_cases p : f k x = 0
    · simp [p]
    have q : angularMix f x ≠ 0 := fun z => p (mix_ac pf k x z)
    rw [Real.log_div p q,div_one]
    ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  simp only [Finset.sum_const,Finset.card_univ,Turn,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,angularMix,entropy,div_one]
  ring


variable [MeasurableSpace Ω] {μ : Measure Ω}

private theorem mix_integrable {f : Turn → Ω → ℝ} (hf : ∀ k, Integrable (f k) μ) :
    Integrable (angularMix f) μ :=
  (integrable_finsetSum _ (fun i _ => hf i)).div_const _

private theorem mix_KL {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x)
    (hf : ∀ k, Integrable (f k) μ) (k : Turn) :
    Integrable (fun x => entropy (f k x) (angularMix f x)) μ := by
  have hg := mix_integrable hf
  have a := (hf k).aestronglyMeasurable
  have c := hg.aestronglyMeasurable
  have h : AEStronglyMeasurable (fun x => entropy (f k x) (angularMix f x)) μ :=
    ((a.mul (a.aemeasurable.div c.aemeasurable).log.aestronglyMeasurable).sub a).add c
  apply ((hf k).mul_const (Real.log 6) |>.add hg).mono' h
  apply ae_of_all
  intro x
  simp only [Real.norm_eq_abs, Pi.add_apply]
  by_cases g : angularMix f x = 0
  · simp [g,mix_ac pf k x g,entropy]
  have p := lt_of_le_of_ne (mix_pos pf x) (Ne.symm g)
  have z : 0 ≤ entropy (f k x) (angularMix f x) := by
    simpa using dual (pf k x) p 0
  rw [abs_of_nonneg z]
  unfold entropy
  rcases (pf k x).eq_or_lt with e|e
  · simp [← e]
  have l : f k x / angularMix f x ≤ 6 := by
    rw [div_le_iff₀ p]
    unfold angularMix
    linarith [Finset.single_le_sum (f := fun j => f j x) (fun j _ => pf j x)
      (Finset.mem_univ k)]
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos e p) l) e.le]

private theorem mix_moment {f : Turn → Ω → ℝ} {v : Ω → Space} {b : ℝ} {u : Space}
    (hf : ∀ k, Integrable (f k) μ)
    (hv : AEStronglyMeasurable v μ) (bv : ∀ x, ‖v x‖ ≤ 1)
    (hu : ∀ k, (∫ x, f k x • v x ∂μ) = turn b k u) :
    (∫ x, angularMix f x • v x ∂μ) = angularFactor b • u := by
  have i (k : Turn) : Integrable (fun x => f k x • v x) μ :=
    (hf k).norm.mono' ((hf k).aestronglyMeasurable.smul hv) (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (bv x))
  simp_rw [angularMix,div_eq_inv_mul,mul_smul,Finset.sum_smul]
  rw [integral_smul,integral_finsetSum _ (fun j _ => i j)]
  simp_rw [hu]
  rw [turn_sum,smul_smul,← mul_assoc,inv_mul_cancel₀ (by norm_num : (6:ℝ) ≠ 0),one_mul]

private theorem gap_integral {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x)
    (hf : ∀ k, Integrable (f k) μ)
    (hk : ∀ k, Integrable (fun x => entropy (f k x) 1) μ) :
    (∑ k, ∫ x, entropy (f k x) (angularMix f x) ∂μ) =
    (∑ k, ∫ x, entropy (f k x) 1 ∂μ) - 6 * ∫ x, entropy (angularMix f x) 1 ∂μ := by
  have a := integrable_finsetSum Finset.univ (fun i _ => hk i)
  have c := integrable_finsetSum Finset.univ (fun i _ => mix_KL pf hf i)
  rw [← integral_finsetSum _ (fun i _ => mix_KL pf hf i),
    ← integral_finsetSum _ (fun i _ => hk i),← integral_const_mul]
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm,← eq_sub_iff_add_eq,← integral_sub a c]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  rw [angular_gap pf]
  ring

/-- Entropy drop at a positive-mass shell for six equal-mass densities with
rotated first moments and equal relative entropy. -/
theorem angular_drop {f : Turn → Ω → ℝ} {v : Ω → Space} {b p H : ℝ} {u : Space}
    (hf : ∀ k, Integrable (f k) μ) (pf : ∀ k x, 0 ≤ f k x)
    (hk : ∀ k, Integrable (fun x => entropy (f k x) 1) μ)
    (hv : AEStronglyMeasurable v μ) (bv : ∀ x, ‖v x‖ ≤ 1)
    (hm : ∀ k, (∫ x, f k x ∂μ) = p) (hp : 0 < p)
    (hu : ∀ k, (∫ x, f k x • v x ∂μ) = turn b k u)
    (he : ∀ k, (∫ x, entropy (f k x) 1 ∂μ) = H) :
    (1-angularFactor b^2)*‖u‖^2/(2*p) ≤ H - ∫ x, entropy (angularMix f x) 1 ∂μ := by
  have m : ∫ x, angularMix f x ∂μ = p := by
    unfold angularMix
    rw [integral_div,integral_finsetSum _ (fun i _ => hf i)]
    simp [hm,Turn]
  have e (k : Turn) : ‖turn b k u - angularFactor b • u‖^2 ≤
      2*p*(∫ x, entropy (f k x) (angularMix f x) ∂μ) := by
    have r := angular_pinsker (hf k) (mix_integrable hf) hv bv (pf k) (mix_pos pf)
      (mix_ac pf k) ((hm k).trans m.symm) (m.symm ▸ hp) (mix_KL pf hf k)
    rw [hu,mix_moment hf hv bv hu,m] at r
    exact r
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => e i
  rw [turn_variance,← Finset.mul_sum,gap_integral pf hf hk] at h
  simp only [he,Finset.sum_const,Finset.card_univ,Turn,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Integrability of the actual post-update entropy. -/
theorem angularMix_integrable {f : Turn → Ω → ℝ} (pf : ∀ k x, 0 ≤ f k x)
    (hf : ∀ k, Integrable (f k) μ)
    (hk : ∀ k, Integrable (fun x => entropy (f k x) 1) μ) :
    Integrable (fun x => entropy (angularMix f x) 1) μ := by
  have a := integrable_finsetSum Finset.univ (fun i _ => hk i)
  have c := integrable_finsetSum Finset.univ (fun i _ => mix_KL pf hf i)
  apply ((a.sub c).div_const 6).congr
  apply ae_of_all
  intro x
  simp only [Pi.sub_apply, angular_gap pf]
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
