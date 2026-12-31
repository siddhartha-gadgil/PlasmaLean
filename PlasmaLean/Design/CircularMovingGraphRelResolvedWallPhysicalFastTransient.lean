/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRapid
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastDiffusive

/-! # Explicit frequency required for the initial angular layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

namespace Diffusive
open MaxwellGroup Discrepancy.Comparison
variable {r : Preparation} {c e R₀ A Y : ℝ} {Ω : Set Space} {x : Zone r c 1} {W : Data}
    (l : SpatialLaunch x e R₀ A Y Ω W)
    {α : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ α i)
variable {m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source (charges e) T ρ M N P G}
    {h : ∀ i, Measurable ((fun (i : Fin 6) (r : ℝ) => α i/r^3) i)}
    {κ : MaxwellGroup.Kernel} {p : 0 ≤ T} {D H : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : MaxwellGroup.History T} {f : ℝ → Total}
variable {χ : Weight} {L K η τ : ℝ}
variable {s J U V B₀ : ℝ}

theorem sector {r u v : ℝ} (p : 0 < s) (m : 0 < r) (q : 1 ≤ v)
    (a : (s^2)⁻¹ * r^3 ≤ u) : Real.exp (-(v*(u/r^3))*s) ≤ s := by
  have b : (s^2)⁻¹ ≤ u/r^3 := (le_div_iff₀ (by positivity)).mpr a
  have w : s⁻¹ ≤ v*(u/r^3)*s := by
    calc
      _ = (s^2)⁻¹ * s := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (b.trans (le_mul_of_one_le_left (le_trans (by positivity) b) q)) p.le
  rw [neg_mul,Real.exp_neg,inv_le_comm₀ (by positivity) p]
  exact w.trans (by linarith [Real.add_one_le_exp (v*(u/r^3)*s)])

include l in
theorem layer (p : 0 < s) (a : ∀ i, (s^2)⁻¹ * R₀^3 ≤ α i) (z : Phase) :
    |spin x e W α s z - radialSeed x e W z| ≤ s * envelope x e W z := by
  obtain ⟨_,_,j⟩ := piece_ball l
  rw [scalar_mask]
  unfold spin Angular.angular limitTrace Angular.evolve Angular.weighted Angular.envelope
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  by_cases v : k = .scalar
  · simp only [v,level,zero_mul,neg_zero,Real.exp_zero,constantMask,↓reduceIte,piece,
      sub_self,abs_zero]
    exact mul_nonneg p.le (abs_nonneg _)
  by_cases y : z.2.2 = 0
  · simp [y,piece,part_at_zero _ v]
  rw [constantMask,ite_eq_right v,zero_mul,sub_zero,abs_mul,abs_of_pos (Real.exp_pos _)]
  by_cases h : piece x e W k z.2.1 z.1 z.2.2 = 0
  · simp [piece] at h ⊢
    simp [h]
  have m : 1 ≤ level k := by cases k <;> first | exact False.elim (v rfl) | norm_num [level]
  exact mul_le_mul_of_nonneg_right (sector p (norm_pos_iff.mpr y) m
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (j _ _ _ _ h).2 3) (by positivity)).trans (a _))) (abs_nonneg _)

include l hp in
theorem spin_rate (p : 0 < s) (a : ∀ i, (s^2)⁻¹ * R₀^3 ≤ α i) :
    Bound (spin x e W α s - radialSeed x e W) (s * size (envelope x e W)) := by
  have q := (spin_bound l hp p.le).mem.sub (scalar_mem l)
  have z := envelope_memLp l 2
  refine ⟨q,?_⟩
  rw [size_eq q,size_eq z]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [q.coeFn_toLp,z.coeFn_toLp] with y b u
  rw [b,u,Pi.sub_apply,Real.norm_eq_abs,Real.norm_of_nonneg (envelope_nonneg ..)]
  exact layer l p a y

end Diffusive

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
