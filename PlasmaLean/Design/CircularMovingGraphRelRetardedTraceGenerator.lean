/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceCone
public import PlasmaLean.Design.CircularMovingGraphRelAngularLimitStrong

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

open Average (Spacetime)

theorem Test.density_generator (j : Test χ) (t : ℝ) :
    ∀ᵐ z ∂ν, (multi h δ).generator 1 δ (j.density t) z =
      Sample.rotTest χ rate δ (WithLp.toLp 2 (t,z.1)) z.2 := by
  filter_upwards [(multi h δ).generator_ae 1 δ (j.density t),j.density_ae t,
    ae_all_iff.mpr fun i => ((multi h δ).mp i).quasiMeasurePreserving.ae (j.density_ae t)]
    with z a b d
  rw [a,b,Finset.sum_congr rfl (fun i _ => d i)]
  rfl

theorem Test.generator_bound (j : Test χ) (c : ∀ i, ContDiff ℝ 2 (χ i))
    {K : Set Spacetime} (cp : IsCompact K)
    {L ε : ℝ} (pe : 0 < ε) (b : Sample.Singular L rate) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ δ > 0, ∀ t, ∀ᵐ z ∂ν,
      WithLp.toLp 2 (t,z.1) ∈ K → ε ≤ ‖z.2.2‖ → ‖z.2.2‖ ≤ L →
      |(multi h δ).generator 1 δ (j.density t) z| ≤ A := by
  choose D bd using b
  choose C pc f using fun i => Sample.param_op (Sample.slice_smooth c i) cp (L+1)
  let a := fun i => C i * |D i| / ε^2
  have n : ∀ i, 0 ≤ a i := fun i =>
    div_nonneg (mul_nonneg (pc i) (abs_nonneg _)) (sq_nonneg _)
  refine ⟨∑ i, a i, Finset.sum_nonneg (fun _ _ => n _), fun d pd t => ?_⟩
  filter_upwards [j.density_generator (h:=h) (δ:=d) t] with z hz
  intro hk lo hi
  have q := pe.trans_le lo
  have r := hi.trans_lt (lt_add_one L)
  obtain ⟨p1,b1⟩ := (bd z.2.1).2 z.2.2 (mem_ball_zero_iff.mpr r) (norm_pos_iff.mp q)
  rw [hz]
  refine (f z.2.1 _ hk z.2.2 r.le _ d p1 pd).trans ?_
  refine le_trans ?_ (Finset.single_le_sum (f:=a) (fun _ _ => n _) (Finset.mem_univ z.2.1))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b1 (pc _))
    (norm_nonneg _)).trans ?_
  rw [show C z.2.1 * (D z.2.1 / ‖z.2.2‖ ^ 3) * ‖z.2.2‖ =
    C z.2.1 * D z.2.1 / ‖z.2.2‖ ^ 2 by field_simp]
  exact div_le_div₀ (mul_nonneg (pc _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_abs_self _) (pc _)) (by positivity) (by gcongr)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
