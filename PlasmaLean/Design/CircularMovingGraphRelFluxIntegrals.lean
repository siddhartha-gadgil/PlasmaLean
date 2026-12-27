/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelFluxPressure


/-! # Observable powers supported on accepted events -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

variable {θ c : ℝ}

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {q t : ℝ} {u v : ℝ → Space → ℝ} {ht : θ ∈ Icc (15:ℝ) 15.01}
   (d : Depletion (law ht) (law ht) q 10 (kernel c θ) u v)
   {P Q : Space × Space → ℝ} {B : ℝ}

include d

theorem continuous_power (m : Measurable P)
    (b : ∀ p, kernel c θ p ≠ 0 → ‖P p‖ ≤ B) (pb : 0 ≤ B) :
    ContinuousOn (spent (law ht) (law ht) q (kernel c θ) u v P) (Icc 0 10) := by
  let f := {p | kernel c θ p ≠ 0}.indicator P
  have a : Measurable f := m.indicator ((measurableSet_singleton (0:ℝ)).preimage d.kernel).compl
  have w (p) : ‖f p‖ ≤ B := by
    by_cases z : kernel c θ p = 0
    · simpa [f,z] using pb
    simpa [f,z] using b p z
  refine (d.continuous_spent a w).congr ?_
  intro r _
  unfold spent
  refine congrArg (fun x => q/4*x) (integral_congr_ae (ae_of_all _ (fun p => ?_)))
  by_cases z : kernel c θ p = 0
  · simp [z]
  simp [f,z]

theorem power_int (m : Measurable P) (b : ∀ p, kernel c θ p ≠ 0 → ‖P p‖ ≤ B)
    (h : t ∈ Icc (0:ℝ) 10) :
    Integrable (fun p => P p * events (kernel c θ) u v t p) ((law ht).prod (law ht)) := by
  obtain ⟨i,n⟩ := event_data d h
  refine (i.const_mul B).mono' (m.aestronglyMeasurable.mul i.aestronglyMeasurable) ?_
  filter_upwards with p
  by_cases z : kernel c θ p = 0
  · simp [events,z]
  rw [norm_mul,Real.norm_of_nonneg (n _)]
  exact mul_le_mul_of_nonneg_right (b p z) (n p)

theorem power_bounds {a b : ℝ} (m : Measurable P) (pn : 0 ≤ a)
    (w : ∀ p, kernel c θ p ≠ 0 → P p ∈ Icc a b)
    (h : t ∈ Icc (0:ℝ) 10) :
    a * eventRate (law ht) (law ht) q (kernel c θ) u v t ≤
      spent (law ht) (law ht) q (kernel c θ) u v P t ∧
    spent (law ht) (law ht) q (kernel c θ) u v P t ≤
      b * eventRate (law ht) (law ht) q (kernel c θ) u v t := by
  obtain ⟨i,n⟩ := event_data d h
  have j := power_int d m (B := b) (fun p z => by
    rw [Real.norm_of_nonneg (pn.trans (w p z).1)]
    exact (w p z).2) h
  have a₁ := i.const_mul a
  have b₁ := i.const_mul b
  have l := integral_mono a₁ j (fun p => by
    by_cases z : kernel c θ p = 0
    · simp [events,z]
    exact mul_le_mul_of_nonneg_right (w p z).1 (n p))
  have r := integral_mono j b₁ (fun p => by
    by_cases z : kernel c θ p = 0
    · simp [events,z]
    exact mul_le_mul_of_nonneg_right (w p z).2 (n p))
  rw [integral_const_mul] at l r
  have pq : 0 ≤ q/4 := by linarith [d.scale.1]
  rw [eventRate,spent,mul_left_comm a,mul_left_comm b]
  exact ⟨mul_le_mul_of_nonneg_left l pq,mul_le_mul_of_nonneg_left r pq⟩

theorem power_le (m : Measurable P) (b : ∀ p, kernel c θ p ≠ 0 → ‖P p‖ ≤ B)
    (w : ∀ p, kernel c θ p ≠ 0 → 0 ≤ P p ∧ P p ≤ Q p)
    (i : Integrable (fun p => kernel c θ p * Q p) ((law ht).prod (law ht)))
    (h : t ∈ Icc (0:ℝ) 10) :
    spent (law ht) (law ht) q (kernel c θ) u v P t ≤
      q/4 * ∫ p, kernel c θ p * Q p ∂(law ht).prod (law ht) := by
  refine mul_le_mul_of_nonneg_left (integral_mono (power_int d m b h) i ?_)
    (by linarith [d.scale.1] : 0 ≤ q/4)
  intro p
  by_cases z : kernel c θ p = 0
  · simp [z]
  have l : events (kernel c θ) u v t p ≤ kernel c θ p :=
    (mul_le_of_le_one_right (mul_nonneg (d.range p).1 ((d.du t h).2 p.1))
      (d.flip.upper h p.2)).trans (mul_le_of_le_one_right (d.range p).1 (d.upper h p.1))
  dsimp only
  rw [mul_comm (kernel c θ p) (Q p)]
  exact mul_le_mul (w p z).2 l ((event_data d h).2 p) ((w p z).1.trans (w p z).2)

end Kernel
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
