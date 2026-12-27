/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveBounds

/-! # Lift of the corrected planar weight to joint tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

/-- The three-dimensional position is projected onto the normal axis. -/
def flat : Domain →L[ℝ] (ℝ × ℝ) × Space :=
  let a := ContinuousLinearMap.fst ℝ ℝ Point
  let b := (ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  (a.prod ((EuclideanSpace.proj 2).comp b)).prod proj

theorem flat_apply (z : Domain) : flat z = ((z.1,z.2.1 2),z.2.2) := rfl

theorem ae_smooth {φ : Domain → ℝ} (T : ℝ) (K : Set Space)
    (d : ∀ z : Domain, z.2.2 ≠ 0 → ContDiffAt ℝ ∞ φ z) :
    AEStronglyMeasurable φ (region T K) := by
  let b (n : ℕ) := 1/((n:ℝ)+1)
  have n (j : ℕ) : 0 < b j := by unfold b; positivity
  have t : Tendsto b atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall n⟩
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun j => mask (b j) φ)
    (fun j => (mask_smooth (n j) le_rfl d).continuous.aestronglyMeasurable) ?_
  filter_upwards [ae_momentum T K] with z u
  simpa only [mask,Function.comp_apply,one_mul] using ((pointwise u).comp t).mul_const (φ z)

theorem w_le {ε : ℝ} (p : 0 < ε) (y : Space) : w ε ‖y‖ ≤ (ε^2)⁻¹ :=
  by
    simpa only [one_div,w,Compensated.w] using
      one_div_le_one_div_of_le (sq_pos_of_pos p) (le_add_of_nonneg_right (sq_nonneg ‖y‖))

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h b U : ℝ} (s : Setup r i α R)

def lift (ε h : ℝ) (z : Domain) := s.zeta ε h (flat z)

theorem lift_smooth (ε : ℝ) (p : 0 < h) (z : Domain) (u : z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (lift s ε h) z :=
  (s.smooth ε p (z.1,z.2.1 2) (norm_pos_iff.mpr u)).comp z flat.contDiff.contDiffAt

theorem lift_bound (a : 0 < ε) (n : 0 ≤ h) (b : h ≤ 1) (z : Domain) :
    |lift s ε h z| ≤ 5/4 * (ε^2)⁻¹ := by
  obtain ⟨u,v⟩ := s.sandwich ε n b (z.1,z.2.1 2) z.2.2
  have j : 0 ≤ lift s ε h z :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (Compensated.wp _ _)).trans u
  rw [abs_of_nonneg j]
  exact v.trans (mul_le_mul_of_nonneg_left (w_le a _) (by norm_num))

/-- The outer multiplier is free to include a terminal cutoff, spatial
localization and an outer momentum cutoff. -/
def weighted (ε h : ℝ) (ψ : Domain → ℝ) := ψ * lift s ε h

theorem weighted_smooth {ψ : Domain → ℝ} (c : ContDiff ℝ ∞ ψ) (ε : ℝ) (p : 0 < h)
    (z : Domain) (u : z.2.2 ≠ 0) : ContDiffAt ℝ ∞ (weighted s ε h ψ) z :=
  c.contDiffAt.mul (lift_smooth s ε p z u)

theorem weighted_test {ψ : Domain → ℝ} (c : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ)
    (ε : ℝ) (p : 0 < h) (v : 0 < b) :
    ContDiff ℝ ∞ (mask b (weighted s ε h ψ)) ∧
    HasCompactSupport (mask b (weighted s ε h ψ)) ∧
    ∀ z : Domain, ‖z.2.2‖ ≤ b → mask b (weighted s ε h ψ) z = 0 :=
  ⟨mask_smooth v le_rfl (weighted_smooth s c ε p),mask_compact _ (k.mul_right),
    fun _ j => mask_vanish v _ j⟩

theorem weighted_bound {ψ : Domain → ℝ} (c : ∀ z, |ψ z| ≤ U)
    (a : 0 < ε) (n : 0 ≤ h) (b : h ≤ 1) (z : Domain) :
    |weighted s ε h ψ z| ≤ U*(5/4 * (ε^2)⁻¹) := by
  rw [weighted,Pi.mul_apply,abs_mul]
  exact mul_le_mul (c z) (lift_bound s a n b z) (abs_nonneg _) ((abs_nonneg _).trans (c z))

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
