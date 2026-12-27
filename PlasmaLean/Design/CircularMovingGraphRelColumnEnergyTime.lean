/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Removing the final time cutoff from the kinetic energy estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open MeasureTheory Set Filter Topology Real
open scoped ContDiff

variable {T c A : ℝ} {D Err : ℝ → ℝ}

private def terminalWeight (T : ℝ) (n : ℕ) (t : ℝ) :=
  smoothTransition ((n:ℝ) * (T-t))

private theorem terminal_properties (T : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (terminalWeight T n) ∧ terminalWeight T n T = 0 ∧
    ∀ t, terminalWeight T n t ∈ Icc (0:ℝ) 1 ∧ deriv (terminalWeight T n) t ≤ 0 := by
  have a : Antitone (terminalWeight T n) := fun _ _ h =>
    smoothTransition.monotone (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by positivity))
  exact ⟨smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)),
    by simp [terminalWeight],fun t =>
      ⟨⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩,a.deriv_nonpos⟩⟩

private theorem terminal_weighted (d : IntegrableOn D (Ioc 0 T)) (n : ℕ) :
    IntegrableOn (fun t => terminalWeight T n t * D t) (Ioc 0 T) := by
  apply Integrable.bdd_mul (c:=1) d (terminal_properties T n).1.continuous.aestronglyMeasurable
  filter_upwards with t
  obtain ⟨l,u⟩ := ((terminal_properties T n).2.2 t).1
  rwa [Real.norm_of_nonneg l]

private theorem terminal_limit (d : IntegrableOn D (Ioc 0 T)) :
    Tendsto (fun n => ∫ t in Ioc 0 T, terminalWeight T n t * D t) atTop
      (𝓝 (∫ t in Ioc 0 T, D t)) := by
  refine tendsto_integral_of_dominated_convergence (fun t => ‖D t‖)
    (fun n => (terminal_weighted d n).aestronglyMeasurable) d.norm ?_ ?_
  · intro n
    filter_upwards with t
    obtain ⟨l,u⟩ := ((terminal_properties T n).2.2 t).1
    rw [norm_mul,Real.norm_of_nonneg l]
    exact mul_le_of_le_one_left (norm_nonneg _) u
  have a : ∀ᵐ t ∂volume.restrict (Ioc 0 T), t ∈ Ioo 0 T := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [a] with t ht
  have l := tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr ht.2)
  apply tendsto_const_nhds.congr'
  filter_upwards [l.eventually (eventually_ge_atTop 1)] with n hn
  simp only [terminalWeight,smoothTransition.one_of_one_le hn,one_mul]

/-- A smooth terminal cutoff suffices to bound the full dissipation.
The auxiliary current may depend on the cutoff. Integrability suffices
for both the dissipation and the error, including signed integrands. -/
theorem energy_time_ae (p : 0 < T) (d : IntegrableOn D (Ioc 0 T))
    (e : IntegrableOn Err (Ioc 0 T))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ T = 0 →
      (∀ t ∈ Icc 0 T, ψ t ∈ Icc (0:ℝ) 1 ∧ deriv ψ t ≤ 0) →
      ∃ J : ℝ → ℝ, IntegrableOn J (Ioc 0 T) ∧ -A ≤ (∫ t in Ioc 0 T, J t) ∧
        ∀ᵐ t ∂volume.restrict (Ioc 0 T), J t ≤ c + Err t - ψ t * D t / 2) :
    (∫ t in Ioc 0 T, D t) ≤ 2 * (A + T*c + ∫ t in Ioc 0 T, Err t) := by
  apply le_of_tendsto (terminal_limit d)
  filter_upwards with n
  obtain ⟨s,z,b⟩ := terminal_properties T n
  obtain ⟨J,j,u,v⟩ := h _ s z (fun t _ => b t)
  have m : IntegrableOn (fun _ => c) (Ioc 0 T) := integrableOn_const measure_Ioc_lt_top.ne
  have f : IntegrableOn (fun t => c + Err t) (Ioc 0 T) := m.add e
  have g := (terminal_weighted d n).div_const 2
  have l : -A ≤ ∫ t in Ioc 0 T, c + Err t - terminalWeight T n t * D t / 2 :=
    u.trans (integral_mono_ae j (f.sub g) v)
  rw [integral_sub f g,integral_div,integral_add m e,setIntegral_const,Real.volume_real_Ioc,
    sub_zero,max_eq_left p.le,smul_eq_mul] at l
  linarith

theorem energy_time (p : 0 < T) (d : IntegrableOn D (Ioc 0 T))
    (e : IntegrableOn Err (Ioc 0 T))
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → ψ T = 0 →
      (∀ t ∈ Icc 0 T, ψ t ∈ Icc (0:ℝ) 1 ∧ deriv ψ t ≤ 0) →
      ∃ J : ℝ → ℝ, IntegrableOn J (Ioc 0 T) ∧ -A ≤ (∫ t in Ioc 0 T, J t) ∧
        ∀ t ∈ Icc 0 T, J t ≤ c + Err t - ψ t * D t / 2) :
    (∫ t in Ioc 0 T, D t) ≤ 2 * (A + T*c + ∫ t in Ioc 0 T, Err t) := by
  apply energy_time_ae p d e
  intro ψ s z l
  obtain ⟨J,j,u,v⟩ := h ψ s z l
  exact ⟨J,j,u,(ae_restrict_mem measurableSet_Ioc).mono fun t ht => v t (Ioc_subset_Icc_self ht)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
