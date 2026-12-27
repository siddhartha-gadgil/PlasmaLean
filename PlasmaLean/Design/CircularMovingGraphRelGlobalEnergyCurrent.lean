/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyCoil

/-! # Current support and electric forcing on the occupied phase cylinder -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

variable {S L C : ℝ} {a : ℕ → Space} {s : Sensors} {P' : Parameters}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ}

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {τ ρ M N P R δ : ℕ → ℝ} {G : ℕ → ℝ → Cell → Cell}
    {src : ∀ n, Source q (τ n) (ρ n) (M n) (N n) (P n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ τ n} {D : ℕ → Flight.Field}
    {x : ℕ → Total} {Y : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (τ n)} {f : ℕ → ℝ → Total}
    {T : ℝ} {b₀ : Space} {h : ℕ → ℝ} {V : MaxwellGroup.State}


namespace Sample

variable {R₀ : ℝ}
    (w : Sample τ f T L C (fun _ => 0) s P' F z g)
    (r : ∀ n, Pulse (src n) hr m pm (k n) (p n) (D n) (δ n) R₀ (x n) (Y n) (u n) (f n))

include w r
theorem global_current_support {J : ℝ → MaxwellGroup.State} {A : Set Space}
    (val : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ⇑(J t) =ᵐ[volume] sourceMoment m q L g t)
    (pd : ∀ n, 0 < δ n) (init : ∀ n, ∀ᵐ y ∂ν, y.1 ∉ A → x n y = 0) :
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, y ∉ cthickening t A → (-J t) y = 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ y, ∀ b, inner ℂ (magnetic b) ((-J t) y) = 0) := by
  constructor
  · have nt : ∀ᵐ t ∂volume, t ≠ T := by simp [ae_iff]
    filter_upwards [val,w.moments m q pm,ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae nt]
      with t h u l nt
    have inside := eventually_inside w.reach w.mono
      (show t ∈ Ioo 0 T from ⟨l.1,lt_of_le_of_ne l.2 nt⟩)
    have off n (a : t ∈ Ioo 0 (τ (z n))) := (r (z n)).current_cone (pd _) (init _)
      (Ioo_subset_Icc_self a)
    filter_upwards [u,h,Lp.coeFn_neg (J t),ae_all_iff.mpr fun n => ae_all_iff.mpr (off n)]
      with y v i e o a
    rw [e,Pi.neg_apply,i,neg_eq_zero]
    refine tendsto_nhds_unique v (tendsto_const_nhds.congr' ?_)
    filter_upwards [inside] with n hn
    rw [zero_add,o n hn a]
  filter_upwards [val] with t j
  filter_upwards [j,Lp.coeFn_neg (J t)] with y i e
  intro b
  rw [e,Pi.neg_apply,i,inner_neg_right,neg_eq_zero,sourceMoment,← integral_inner]
  · apply integral_eq_zero_of_ae
    filter_upwards with a
    simp only [Species.weight,← Complex.coe_smul,inner_smul_right,
      WaveZone.magnetic_orthogonal,mul_zero,Pi.zero_apply]
  let v := cellsOf L g (WithLp.toLp 2 (t,y))
  have c := Species.weight_cont m q pm
  refine ((L1.integrable_coeFn v).norm.mul_const ‖q‖).mono'
    ((L1.integrable_coeFn v).aestronglyMeasurable.smul c.aestronglyMeasurable) ?_
  filter_upwards with a
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (Species.weight_norm m q pm a) (norm_nonneg _)

end Sample
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
