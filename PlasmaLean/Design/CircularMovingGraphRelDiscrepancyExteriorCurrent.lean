/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorBalance
public import PlasmaLean.Design.CircularMovingGraphRelCapLocalObserve

/-! # Squared phase distance on damped cones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Exterior
open Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal


variable {m q : Fin 6 → ℝ} {L : ℝ} {Y : Pulse.Exterior.Profile}

def cellFlow (m q : Fin 6 → ℝ) (u : Cell) :=
  ∫ y, u y • Species.weight m q y ∂Species.μ

theorem flow_int (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (u : Cell) :
    Integrable (fun y => u y • Species.weight m q y) Species.μ := by
  apply ((L1.integrable_coeFn u).norm.mul_const ‖q‖).mono'
    ((Lp.aestronglyMeasurable u).smul (Species.weight_cont m q pm).aestronglyMeasurable)
  filter_upwards with y
  change ‖u y • Species.weight m q y‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (weight_norm m q pm y) (norm_nonneg _)

theorem radial_zero (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) {t : ℝ} {V : Cell}
    (rad : Radial Y) (v : ⇑V =ᵐ[Species.μ] value Y t) : cellFlow m q V = 0 := by
  unfold cellFlow
  rw [integral_prod _ (flow_int pm q V),integral_count]
  apply Finset.sum_eq_zero
  intro i _
  have eq := Rel.Kernel.Local.Reaction.species_ae v i
  let F := fun p : Space => value Y t (i,p) • Species.weight m q (i,p)
  have n : (fun p => F (-p)) =ᵐ[volume] fun p => -F p := by
    filter_upwards with p
    have d : value Y t (i,-p) = value Y t (i,p) := rad i t _ _ (norm_neg _)
    have l : Species.electric (Average.V (m i) (-p)) = -Species.electric (Average.V (m i) p) := by
      have e : Average.V (m i) (-p) = -Average.V (m i) p := by simp [Average.V,Rel.Collision.H]
      rw [e]
      ext a
      fin_cases a <;> simp [Species.electric]
    simp only [F,d,Species.weight,l,smul_neg]
  have h := integral_congr_ae n
  rw [integral_neg,integral_neg_eq_self] at h
  have zero : (∫ p, F p) = 0 := by
    apply (smul_eq_zero.mp (show (2:ℝ) • (∫ p, F p) = 0 by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact h)).resolve_left (by norm_num)
  exact (integral_congr_ae (eq.mono fun p a => congrArg (fun c : ℝ => c • Species.weight m q (i,p)) a)).trans zero

def flowCost (q : Fin 6 → ℝ) (L : ℝ) :=
  ∫ y, (CapLocal.slab L).indicator (fun _ => ‖q‖) y ^ 2 ∂Species.μ

theorem flow_le (pm : ∀ i, 0 < m i) {u v : Cell}
    (a : MemLp (⇑u) 2 Species.μ) (b : MemLp (⇑v) 2 Species.μ)
    (p : confined L u) (r : confined L v) (z : cellFlow m q v = 0) :
    ‖cellFlow m q u‖^2 ≤ distSq u v * flowCost q L := by
  let g := (CapLocal.slab L).indicator (fun _ => ‖q‖)
  have h : MemLp g 2 Species.μ := memLp_indicator_const _
    (CapLocal.slab_compact L).measurableSet.nullMeasurableSet _
      (.inr (CapLocal.slab_compact L).measure_lt_top.ne)
  have c := (a.sub b).norm
  have j : ‖cellFlow m q u‖ ≤ ∫ y, ‖u y - v y‖ * g y ∂Species.μ := by
    rw [← sub_zero (cellFlow m q u),← z,cellFlow,cellFlow,
      ← integral_sub (flow_int pm q u) (flow_int pm q v)]
    apply norm_integral_le_of_norm_le (c.integrable_mul h)
    filter_upwards [p,r] with y i k
    rw [← sub_smul,norm_smul,Pi.mul_apply,Pi.sub_apply]
    by_cases e : y ∈ CapLocal.slab L
    · rw [show g y = ‖q‖ from indicator_of_mem e _]
      exact mul_le_mul_of_nonneg_left (weight_norm m q pm y) (norm_nonneg _)
    have n : y.2 ∉ closedBall 0 L := fun a => e ⟨trivial,a⟩
    simp [i n,k n]
  have t := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := Species.μ)
    Real.HolderConjugate.two_two (f := fun y => ‖u y - v y‖) (g := g)
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ =>
      indicator_nonneg (fun _ _ => norm_nonneg _) _) (by simpa using! c) (by simpa using h)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs] at t
  refine (pow_le_pow_left₀ (norm_nonneg _) (j.trans t) 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  rfl
