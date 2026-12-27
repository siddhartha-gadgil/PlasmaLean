/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildGauss
public import PlasmaLean.Design.CircularMovingGraphRelJumpPairMix

/-! # Scattering preserves the gain bounds and the support of the solution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species RelJump
open scoped ENNReal


variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {M N ρ T δ P : ℝ} {K : ℝ≥0}
  {F : ℝ → Lp ℝ r ν → Lp ℝ r ν}
  {rate : Fin 6 → ℝ → ℝ} (h : ∀ i, Measurable (rate i))

theorem mix_box (Y : Law Species.μ) {x : Lp ℝ r ν} (b : Box M x) :
    Box M (Y.mix r x) := by
  have m (k) := (Y.mp k).quasiMeasurePreserving.ae b
  filter_upwards [Y.mix_ae r x,ae_all_iff.mpr m] with z e a
  rw [e]
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => (a k).1) (by norm_num),
    (div_le_iff₀ (by norm_num : (0:ℝ)<6)).mpr ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ _ (fun k _ => (a k).2)).trans_eq ?_
  simp [Turn,Fintype.card_prod,mul_comm]

def rotateGain (h : ∀ i, Measurable (rate i)) (δ : ℝ)
    (F : ℝ → Lp ℝ r ν → Lp ℝ r ν) (t : ℝ) (x : Lp ℝ r ν) :=
  F t x + δ⁻¹ • (multi h δ).mix r x

theorem Safe.rotate (a : Safe F K T ρ M N) (d : 0 < δ) :
    Safe (rotateGain h δ F) (K + ‖δ⁻¹ • (multi h δ).mix r‖₊) T (ρ+δ⁻¹) M N := by
  refine ⟨a.start,a.growth,add_nonneg a.loss (inv_pos.mpr d).le,?_,?_,?_⟩
  · exact a.joint.add (((δ⁻¹ • (multi h δ).mix r).continuous.comp continuous_snd).continuousOn)
  · intro t ht
    exact (a.lip t ht).add (δ⁻¹ • (multi h δ).mix r).lipschitzWith.lipschitzOnWith
  intro t ht x j
  rw [show (ρ+δ⁻¹)*(M+t*N)+N = ρ*(M+t*N)+N + δ⁻¹*(M+t*N) by ring]
  exact (a.gain t ht x j).add ((mix_box (multi h δ) j).smul (inv_pos.mpr d).le)

variable {G : ℝ → Total → Total}

theorem rotate_off (Q : Phase → Prop) {t : ℝ} {x : Total} {Y : Law Species.μ}
    (e : ∀ᵐ z ∂ν, Q z → G t x z = 0) (u : ∀ᵐ z ∂ν, Q z → Y.mix 1 x z = 0)
    (c : ℝ) : ∀ᵐ z ∂ν, Q z → (G t x + c • Y.mix 1 x) z = 0 := by
  filter_upwards [e,u,Lp.coeFn_add (G t x) (c • Y.mix 1 x),Lp.coeFn_smul c (Y.mix 1 x)]
    with z a b i j q
  rw [i,Pi.add_apply,a q,j,Pi.smul_apply,b q,smul_zero,zero_add]

theorem Local.rotate (l : Local G T) (δ : ℝ) : Local (rotateGain h δ G) T := by
  intro t ht a r x b
  exact rotate_off _ (l t ht a r x b) ((multi h δ).mix_preserves 1
    (S := {z | z.1 ∈ closedBall a r}) b (fun _ _ j => j)) _

theorem rotate_momentum (l : MomentumLocal P T G) (δ : ℝ) :
    MomentumLocal P T (rotateGain h δ G) := by
  intro t ht r hr x b
  have z := l t ht r hr x b
  apply rotate_off _ z
  simpa only [mem_closedBall,dist_zero_right,not_le] using
    multi_support h δ 1 x (fun _ => r) (by simpa using b)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
