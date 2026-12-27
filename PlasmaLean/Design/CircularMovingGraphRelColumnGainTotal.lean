/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnGainDirection

/-! # Summed birth gains in all six physical components -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local Kernel.Local.Reaction Rel.Transfer
open scoped NNReal

namespace Gain

variable {C L : ℝ} {P : Parameters} {θ : Cell → ℝ}

private theorem empty {G : Y → ℝ} (m : Measurable G)
    (e : ∀ᵐ z : ℝ, ∀ᵐ x : Space, G (z,x) = 0)
    (η : ℝ) (v : ℝ → ℝ) : Variation.A η v G = 0 := by
  have h : ∀ᵐ y : Y, G y = 0 :=
    (Measure.ae_prod_iff_ae_ae (p:=fun y => G y = 0)
      (measurableSet_eq_fun m measurable_const)).mpr e
  unfold Variation.A
  rw [Measure.volume_eq_prod]
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with x a b
  simp [Variation.pair,increment,a,b]

def born (P : Parameters) (θ : Cell → ℝ) (i : Fin 6) (u : Cell) (x : Space) :=
  Reaction.place 4 (daughter P alpha θ u) (i,x) +
    Reaction.place 5 (daughter P neutron θ u) (i,x)

theorem actual (d : Calibrated) (i : Fin 6) {u : Cell} (h : Kinetic.Packed P C L u) :
    ∀ᵐ x, Direct.birth d P i u x = born P (rawGate d) i u x := by
  have a := physical_fuels P h.fuel le_rfl
  filter_upwards [a.birth heliumChart channels.1,a.birth neutronChart channels.2] with x b c
  simp [Direct.birth,born,Reaction.place,daughter,b,c,mul_add,mul_ite]

/-- Uniform in all six weight choices and every positive difference scale.
The same proof covers the ungated and physically gated pair. -/
theorem total_bound (c : 0 ≤ C) (b : ActivationBound P C L θ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {η ε R B : ℝ} {V : Fin 6 → ℝ → ℝ}
      {F J : Fin 6 → Y → ℝ} {U : ℝ → Cell},
      (∀ i, Variation.Weight ε (V i)) → 0 < η → η ≤ ε → ε ≤ 1 →
      Direct.Data L C U F → (∀ᵐ z, Kinetic.Packed P C L (U z)) →
      (∀ i, Variation.Slot R B (J i)) →
      (∀ i, ∀ᵐ z, ∀ᵐ x, J i (z,x) = born P θ i (U z) x) →
      Variation.total η V J ≤ K * (1+Variation.total η V F) := by
  obtain ⟨A,a,k⟩ := pair_bound heliumChart channels.1 alpha_annular c b
  obtain ⟨D,d,h⟩ := pair_bound neutronChart channels.2 neutron_annular c b
  refine ⟨A+D,add_nonneg a d,?_⟩
  intro η ε R B V F J U m p q l f g u e
  have i := k f g m (m 4) p q l (u 4) (by simpa [born,Reaction.place] using e 4)
  have j := h f g m (m 5) p q l (u 5) (by simpa [born,Reaction.place] using e 5)
  have z (x : Fin 6) (r : x ≠ 4) (s : x ≠ 5) : Variation.A η (V x) (J x) = 0 :=
    empty (u x).meas (by simpa [born,Reaction.place,r,s] using e x) _ _
  rw [add_mul]
  apply le_trans _ (add_le_add i j)
  norm_num [Variation.total,Fin.sum_univ_succ,z]

end Gain
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
