/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module


public import PlasmaLean.Design.CircularMovingGraphBurnEnergy

/-! # Pairwise reaction energies and the velocity-selected fuel cost -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MeasureTheory Set Topology

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q S : ℝ} {k : X × Y → ℝ} {u : ℝ → X → ℝ} {v : ℝ → Y → ℝ}




open Bath.Burn

namespace Depletion
variable (d : Depletion μ ν q S k u v) {x : ℝ → State}
include d


omit d in
private theorem int_bound {W : X × Y → ℝ} {M : ℝ}
    (m : Measurable W) (b : ∀ z, W z ∈ Icc 0 M) :
    Integrable W (μ.prod ν) :=
  .of_bound m.aestronglyMeasurable M (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (b z).1]
    exact (b z).2)

theorem fuel_cost {K : X → ℝ} {J : Y → ℝ} (a : Launch μ K) (b : Launch ν J)
    (cost : (∫ z, (K z.1 + J z.2) * k z ∂μ.prod ν) ≤ 191)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    spent μ ν q k u v (fun z => K z.1 + J z.2) t ∈ Icc 0 (191/400) := by
  let I := fun z : X × Y => K z.1 + J z.2
  have mi : Measurable I := (a.measurable.comp measurable_fst).add
    (b.measurable.comp measurable_snd)
  have ri (z : X × Y) : 0 ≤ I z := add_nonneg (a.window z.1).1 (b.window z.2).1
  have bound (z : X × Y) : I z * k z ∈ Icc 0 (400*16.9) :=
    ⟨mul_nonneg (ri z) (d.range z).1, mul_le_mul
      (by unfold I; linarith [(a.window z.1).2,(b.window z.2).2]) (d.range z).2
      (d.range z).1 (by norm_num)⟩
  let P := fun z : X × Y => I z * (k z * u t z.1 * v t z.2)
  have h (z) : P z ∈ Icc 0 (I z * k z) := by
    have p := mul_nonneg (d.range z).1 ((d.du t ht).2 z.1)
    exact ⟨mul_nonneg (ri z) (mul_nonneg p ((d.dv t ht).2 z.2)),
      mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right p (d.flip.upper ht z.2)).trans
        (mul_le_of_le_one_right (d.range z).1 (d.upper ht z.1))) (ri z)⟩
  have ip : Integrable P (μ.prod ν) := int_bound (mi.mul ((d.kernel.mul
    ((d.du t ht).1.comp measurable_fst)).mul ((d.dv t ht).1.comp measurable_snd)))
    (M := 400*16.9) fun z => ⟨(h z).1,(h z).2.trans (bound z).2⟩
  have np := integral_nonneg (μ := μ.prod ν) (f := P) fun z => (h z).1
  have hp := (integral_mono ip (int_bound (μ := μ) (ν := ν) (mi.mul d.kernel) bound)
    fun z => (h z).2).trans cost
  exact ⟨mul_nonneg (by linarith [d.scale.1]) np,
    (mul_le_mul (by linarith [d.scale.2] : q/4 ≤ 0.01/4) hp np
      (by norm_num)).trans (by norm_num)⟩

theorem alpha_power {H : X × Y → ℝ}
    (m : Measurable H) (h : ∀ z, H z ∈ Icc 3500 3900)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    spent μ ν q k u v H t ∈
      Icc (3500*eventRate μ ν q k u v t) (3900*eventRate μ ν q k u v t) := by
  let P := fun z : X × Y => k z * u t z.1 * v t z.2
  have mp : Measurable P := (d.kernel.mul ((d.du t ht).1.comp measurable_fst)).mul
    ((d.dv t ht).1.comp measurable_snd)
  have hp (z) : P z ∈ Icc 0 16.9 := by
    have p := mul_nonneg (d.range z).1 ((d.du t ht).2 z.1)
    exact ⟨mul_nonneg p ((d.dv t ht).2 z.2),
      ((mul_le_of_le_one_right p (d.flip.upper ht z.2)).trans
        (mul_le_of_le_one_right (d.range z).1 (d.upper ht z.1))).trans (d.range z).2⟩
  have ip := int_bound (μ := μ) (ν := ν) mp hp
  have i := int_bound (μ := μ) (ν := ν) (m.mul mp) (M := 3900*16.9)
    fun z => ⟨mul_nonneg (by linarith [(h z).1]) (hp z).1,
      mul_le_mul (h z).2 (hp z).2 (hp z).1 (by norm_num)⟩
  have l := integral_mono (ip.const_mul 3500) i
    fun z => mul_le_mul_of_nonneg_right (h z).1 (hp z).1
  have r := integral_mono i (ip.const_mul 3900)
    fun z => mul_le_mul_of_nonneg_right (h z).2 (hp z).1
  rw [integral_const_mul] at l r
  have p : 0 ≤ q/4 := by linarith [d.scale.1]
  change q/4 * (∫ z, H z * P z ∂μ.prod ν) ∈ Icc
    (3500 * (q/4 * ∫ z, P z ∂μ.prod ν)) (3900 * (q/4 * ∫ z, P z ∂μ.prod ν))
  rw [mul_left_comm 3500 (q/4),mul_left_comm 3900 (q/4)]
  exact ⟨mul_le_mul_of_nonneg_left l p,mul_le_mul_of_nonneg_left r p⟩

end Depletion

end PlasmaLean.Circular.Construction.Flow.Persist.Burn
