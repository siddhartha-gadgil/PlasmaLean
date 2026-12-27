/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationTime
public import PlasmaLean.Design.CircularMovingGraphRelColumnVariationUnweighted

/-! # The variation and directional estimates for all six slots -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Variation

variable {η ε L M T : ℝ} {V : Fin 6 → ℝ → ℝ} {F : Fin 6 → Y → ℝ}

/-- The pair functional at a single time. The choices of radial weight
can be made independently for each of the six slots. -/
def total (η : ℝ) (V : Fin 6 → ℝ → ℝ) (F : Fin 6 → Y → ℝ) :=
  ∑ i, A η (V i) (F i)

theorem total_nonneg (h : ∀ i, Weight ε (V i)) (p : 0 < η) (F : Fin 6 → Y → ℝ) :
    0 ≤ total η V F :=
  Finset.sum_nonneg fun i _ => A_nonneg (h i) p _

theorem component (h : ∀ i, Weight ε (V i)) (p : 0 < η) (F : Fin 6 → Y → ℝ) (i : Fin 6) :
    A η (V i) (F i) ≤ total η V F :=
  Finset.single_le_sum (f:=fun i => A η (V i) (F i))
    (fun j _ => A_nonneg (h j) p _) (Finset.mem_univ i)

section

variable (f : ∀ i, Slot L M (F i)) (h : ∀ i, Weight ε (V i))
    (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1)
include f h p q l

theorem total_bound :
    total η V F ≤ 6 * (mass L * (M+M) / η) := by
  simpa only [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    using Finset.sum_le_sum (s:=Finset.univ) fun i _ => (f i).A_bound (h i) p q l

theorem total_directional {s : Y} (d : ‖s‖ ≤ η) :
    (∑ i, modulus (base (V i)) (F i) s) ≤ slope * η * total η V F := by
  rw [total,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (f i).directional (h i) p q l d

theorem total_spatial {s : ℝ} (d : |s| ≤ η) :
    (∑ i, ∫ z, beta z * ∫ u : Space, |F i (z+s,u)-F i (z,u)|) ≤
      loss L * (slope * η * total η V F) := by
  rw [total,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (f i).spatial (h i) p q l d

theorem total_momentum {s : Space} (d : ‖s‖ ≤ η) :
    (∑ i, ∫ z, beta z * ∫ u : Space, |F i (z,u+s)-F i (z,u)|) ≤
      loss L * (slope * η * total η V F) := by
  rw [total,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (f i).momentum (h i) p q l d

theorem total_replace {K : Y → ℝ} (k : KernelAt η K) :
    (∑ i, ∫ x, pair η (V i) (F i) K x) ≤ slope * (∫ s, K s) * total η V F := by
  rw [total,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (f i).replace (h i) p q l k

theorem total_ball :
    (∑ i, ∫ x, pair η (V i) (F i) (ballKernel η) x) ≤
      slope * volume.real (ball (0:Y) 1) * total η V F := by
  simpa only [ball_mass p] using total_replace f h p q l (kernel_ball p)

end

variable {G : Fin 6 → ℝ → Y → ℝ}

theorem total_meas (m : ∀ i, Measurable (Function.uncurry (G i)))
    (h : ∀ i, Weight ε (V i)) (p : 0 < η) (q : η ≤ ε) :
    Measurable (fun t => total η V (fun i => G i t)) :=
  Finset.measurable_fun_sum _ fun i _ => A_meas (m i) (h i) p q

theorem total_time (m : ∀ i, Measurable (Function.uncurry (G i)))
    (g : ∀ i, ∀ᵐ t ∂volume.restrict (Ioc 0 T), Slot L M (G i t))
    (h : ∀ i, Weight ε (V i)) (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1) :
    IntegrableOn (fun t => total η V (fun i => G i t)) (Ioc 0 T) :=
  integrable_finsetSum _ fun i _ => A_time (m i) (g i) (h i) p q l

end Variation
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
