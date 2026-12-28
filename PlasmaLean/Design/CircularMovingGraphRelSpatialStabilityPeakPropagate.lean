/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMask
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupVolterra

/-! # Propagation across a position-dependent momentum barrier -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace PathCap

variable {v : ℝ≥0} {T t s P W L : ℝ} {D H : Flight.Field}
    {γ : ℝ → Space} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {ρ δ M N : ℝ} {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ}
    {x₀ : Total} {f : ℝ → Total}


open GraphMetric.Stability.Supremum

variable {R : ℝ → Space → ℝ} {U : ℝ → ℝ → Total →ₗᵢ[ℝ] Total}
    {F : ℝ → Total → Total} {K : ℝ≥0}

/-- Angular redirection need only respect the barrier pointwise.
No differentiated momentum threshold appears in this condition. -/
structure Moves (U : ℝ → ℝ → Total →ₗᵢ[ℝ] Total) (ρ : ℝ) (F : ℝ → Total → Total)
    (R : ℝ → Space → ℝ) (T : ℝ) (K : ℝ≥0) : Prop where
  loss : 0 ≤ ρ
  stream : Streaming U
  gain : Gain F K T
  localize : ∀ t ∈ Icc 0 T, ∀ u, Supported (R t) u → Supported (R t) (F t u)
  flight : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ u,
    Supported (R s) u → Supported (R t) (U s t u)

variable {A l : ℝ}

theorem Moves.reduce (a : Moves U ρ F R T K) (u : Solves U ρ F x₀ T f)
    (init : Supported (R 0) x₀) (pl : 0 < l) (pa : 0 ≤ A)
    (step : 2*(K:ℝ) ≤ l)
    (prior : ∀ s ∈ Icc 0 T, ∀ b : Mask (R s), ‖b.project (f s)‖ ≤ A*Real.exp (l*s))
    (meas : ∀ t ∈ Icc 0 T, Measurable (R t))
    (ht : t ∈ Icc 0 T) (b : Mask (R t)) :
    ‖b.project (f t)‖ ≤ (A/2)*Real.exp (l*t) := by
  have ct := (a.stream.carry_cont ρ).comp
    (continuous_id.prodMk (continuous_const (y:=t) |>.prodMk (a.gain.along u.cont)))
  simp only [Function.comp_def,id_eq] at ct
  let y := fun s => b.project (carry U ρ s t (F s (f s)))
  have j := ct.intervalIntegrable (μ:=volume) 0 t
  have z : b.project (carry U ρ 0 t x₀) = 0 := by
    rw [carried,map_smul,b.erase _ (a.flight 0 t le_rfl ht.1 ht.2 _ init),smul_zero]
  rw [u.equation t ht,map_add,z,zero_add,← b.project.intervalIntegral_comp_comm j]
  have g (s) (hs : s ∈ Ioo 0 t) : |‖y s‖| ≤ ((K:ℝ)*A)*Real.exp (l*s) := by
    have w : s ∈ Icc 0 T := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    obtain ⟨d⟩ := mask _ (meas s w)
    have l₀ : ‖WaveZone.survival ρ t s‖ ≤ 1 := by
      rw [WaveZone.survival,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      nlinarith [a.loss,hs.2]
    have m : LipschitzWith K (fun x => U s t (F s x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x z
      rw [(U s t).isometry.dist_eq]
      exact (a.gain.lip s w).dist_le_mul x z
    have z := d.lip b m (fun x h => a.flight s t w.1 hs.2.le ht.2 _ (a.localize s w x h)) (f s)
    rw [abs_of_nonneg (norm_nonneg _)]
    unfold y
    rw [carried,map_smul,norm_smul,mul_assoc (K:ℝ)]
    exact (mul_le_of_le_one_left (norm_nonneg _) l₀).trans
      (z.trans (mul_le_mul_of_nonneg_left (prior s w d) K.coe_nonneg))
  have w := exponential_integral ht.1 pl (mul_nonneg K.coe_nonneg pa) g
  have h := intervalIntegral.norm_integral_le_integral_norm ht.1 (f:=y) (μ:=volume)
  refine (h.trans ((le_abs_self _).trans w)).trans ?_
  rw [div_le_iff₀ pl]
  linarith only [mul_le_mul_of_nonneg_right step (mul_nonneg pa (Real.exp_pos (l*t)).le)]


/-- A spatially varying barrier measurable on each slice propagates
through the mild equation. There is no continuity requirement on
the barrier as a function of time. -/
theorem Moves.propagate (a : Moves U ρ F R T K) (u : Solves U ρ F x₀ T f)
    (init : Supported (R 0) x₀) (meas : ∀ t ∈ Icc 0 T, Measurable (R t))
    (ht : t ∈ Icc 0 T) : Supported (R t) (f t) := by
  obtain ⟨b⟩ := mask _ (meas t ht)
  apply b.vanishes
  obtain ⟨M,k⟩ := isCompact_Icc.bddAbove_image
    (u.cont.norm.continuousOn (s:=Icc (0:ℝ) T))
  have pM := (norm_nonneg (f t)).trans (k (mem_image_of_mem _ ht))
  let l := 2*(K:ℝ)+1
  have pl : 0 < l := by unfold l; positivity
  have g (n : ℕ) : ∀ s ∈ Icc (0:ℝ) T, ∀ b : Mask (R s),
      ‖b.project (f s)‖ ≤ (M*(1/2)^n)*Real.exp (l*s) := by
    induction n with
    | zero =>
      intro s hs c
      rw [pow_zero,mul_one]
      exact ((c.small _).trans (k (mem_image_of_mem _ hs))).trans
        (le_mul_of_one_le_right pM (Real.one_le_exp (mul_nonneg pl.le hs.1)))
    | succ n ih =>
      intro s hs b
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact a.reduce u init pl (by positivity) (le_add_of_nonneg_right zero_le_one) ih meas hs b
  have j := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have z := ge_of_tendsto ((j.const_mul M).mul_const (Real.exp (l*t)))
    (Eventually.of_forall fun n => g n t ht b)
  simpa using z

end PathCap
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
