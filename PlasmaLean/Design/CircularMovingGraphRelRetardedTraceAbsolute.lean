/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceUniform
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceHuber

/-! # Renormalizing mild L¹ solutions along characteristics -/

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

def absolute : Total → Total :=
  lipschitzWith_one_norm.compLp (norm_zero : ‖(0:ℝ)‖ = 0)

theorem absolute_ae (y : Total) :
    absolute y =ᵐ[ν] (fun z => |y z|) :=
  lipschitzWith_one_norm.coeFn_compLp (norm_zero : ‖(0:ℝ)‖ = 0) y

theorem absolute_cont : Continuous absolute :=
  lipschitzWith_one_norm.continuous_compLp (norm_zero : ‖(0:ℝ)‖ = 0)

def modE (n : ℕ) := Entropy.modulus (Cone.cutoff n) (Cone.cutoff_pos n)

theorem modE_tendsto (y : Total) :
    Tendsto (fun n => (modE n).lift y) atTop (𝓝 (absolute y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let G (n : ℕ) z := ‖(modE n).val (y z) - |y z|‖
  have e : Tendsto (fun n => ∫ z, G n z ∂ν) atTop (𝓝 (∫ _z, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n => ?_) ?_ ((L1.integrable_coeFn y).norm.const_mul 2) ?_
    · exact ((((modE n).lip.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable y)).sub (Lp.aestronglyMeasurable y).norm).norm)
    · filter_upwards with n
      filter_upwards with z
      have j := (modE n).lip.norm_sub_le (y z) 0
      rw [(modE n).zero,sub_zero,sub_zero,show ((modE n).C:ℝ) = 1 by rfl,one_mul] at j
      unfold G
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (by rw [Real.norm_eq_abs |y z|,abs_abs,two_mul]; exact add_le_add j le_rfl)
    filter_upwards with z
    have l : Tendsto Cone.cutoff atTop (𝓝 0) := by
      unfold Cone.cutoff
      simpa only [inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) l
    obtain ⟨a,b⟩ := Entropy.modulus_val _ (Cone.cutoff_pos n) (y z)
    unfold G modE
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr b)]
    linarith
  rw [integral_zero] at e
  refine e.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((modE n).lift y) (absolute y),(modE n).lift_ae y,absolute_ae y]
    with z l b d
  rw [l,Pi.sub_apply,b,d]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
