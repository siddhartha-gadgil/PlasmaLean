/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelJumpLaw

/-! # Six angular jumps on phase density spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath
open scoped ENNReal RealInnerProductSpace

namespace Law
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    (Y : Law μ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

def generator (δ : ℝ) : Density μ p →L[ℝ] Density μ p :=
  δ⁻¹ • (Y.mix p - 1)

theorem generator_ae (δ : ℝ) (u : Density μ p) :
    ∀ᵐ z ∂(volume : Measure Space).prod μ, Y.generator p δ u z =
      ((∑ k, u (Y.phase k z))/6-u z)/δ := by
  filter_upwards [Y.mix_ae p u,Lp.coeFn_sub (Y.mix p u) u,Lp.coeFn_smul δ⁻¹
    (Y.mix p u-u)] with z a b d
  change (δ⁻¹ • (Y.mix p u-u)) z = _
  rw [d,Pi.smul_apply,b,Pi.sub_apply,a,smul_eq_mul,div_eq_inv_mul _ δ]

theorem generator_bound {δ : ℝ} (h : 0 < δ) (u : Density μ p) :
    ‖Y.generator p δ u‖ ≤ (2/δ)*‖u‖ := by
  change ‖δ⁻¹ • (Y.mix p u-u)‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add_left (Y.mix_contract p u) _)) (inv_nonneg.mpr h.le)).trans_eq (by ring)

theorem moment (u : Density μ p) (w : Space × P → ℝ) (inv : ∀ k z, w (Y.phase k z) = w z)
    (h : Integrable (fun z => w z * u z) ((volume : Measure Space).prod μ)) :
    (∫ z, w z * Y.mix p u z ∂(volume : Measure Space).prod μ) =
      ∫ z, w z * u z ∂(volume : Measure Space).prod μ := by
  let F (k : Turn) := (fun z => w z * u z) ∘ Y.phase k
  have m (k) : Integrable (F k) ((volume : Measure Space).prod μ) :=
    ((Y.mp k).integrable_comp h.aestronglyMeasurable).mpr h
  have b (k) : ∫ z, F k z ∂(volume : Measure Space).prod μ =
      ∫ z, w z * u z ∂(volume : Measure Space).prod μ := by
    have e := integral_map (Y.mp k).measurable.aemeasurable
      (f:=fun z => w z * u z) (by rw [(Y.mp k).map_eq];exact h.aestronglyMeasurable)
    rw [(Y.mp k).map_eq] at e
    exact e.symm
  have j : (fun z => w z * Y.mix p u z) =ᵐ[(volume : Measure Space).prod μ]
      fun z => (∑ k, F k z)/6 := by
    filter_upwards [Y.mix_ae p u] with z e
    simp only [e,F,Function.comp_apply,inv,← Finset.mul_sum]
    ring
  rw [integral_congr_ae j,integral_div,integral_finsetSum _ (fun k _ => m k)]
  simp [b,Turn,Fintype.card_prod]

theorem count (u : Density μ 1) :
    ∫ z, Y.mix 1 u z ∂(volume : Measure Space).prod μ =
      ∫ z, u z ∂(volume : Measure Space).prod μ := by
  simpa using Y.moment 1 u (fun _ => 1) (fun _ _ => rfl)
    (by simpa using L1.integrable_coeFn u)

end Law

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump
