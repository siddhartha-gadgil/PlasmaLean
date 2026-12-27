/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTerms
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateJoint

/-! # Integrated penalty for the simultaneous angular and transport errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

namespace Energy

open Planar Flight.Species Rel.Kernel Kernel.Local.Reaction Translate
open scoped NNReal

variable {K : Set Y} {T : ℝ}

/-- The integral of a finite linear combination of error terms can be
expanded on every compact set, with integrability in both variables. -/
private theorem weighted_sum {F : ℝ → Y → ℝ} {G : Fin 3 → ℝ → Y → ℝ}
    (k : IsCompact K) (h : Confined T F) (g : ∀ j, Confined T (G j)) (u v : ℝ) :
    (∫ t in Ioc 0 T, ∫ x in K, u * F t x + v * ∑ j, G j t x) =
      u * (∫ t in Ioc 0 T, ∫ x in K, F t x) +
      v * ∑ j, ∫ t in Ioc 0 T, ∫ x in K, G j t x := by
  have w (j : Fin 3) (_ : j ∈ Finset.univ) := (g j).time_integral k
  rw [← integral_finsetSum Finset.univ w,← integral_const_mul,← integral_const_mul,
    ← integral_add ((h.time_integral k).const_mul u) ((integrable_finsetSum _ w).const_mul v)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have a := Ioc_subset_Icc_self ht
  have r (j : Fin 3) (_ : j ∈ Finset.univ) := (g j).restricted k a
  dsimp only
  rw [integral_add ((h.restricted k a).const_mul u) ((integrable_finsetSum _ r).const_mul v),
    integral_const_mul,integral_const_mul,integral_finsetSum _ r]

theorem penalty_integral {E : ℝ → Y → ℝ} {C : ℝ → Fin 3 → Y → ℝ}
    (k : IsCompact K) (h : Confined T E) (g : ∀ j, Confined T (fun t => C t j))
    (M B R α : ℝ) :
    (∫ t in Ioc 0 T, ∫ x in K, penalty M B R α (E t) (C t) x) =
      2*M*B * (∫ t in Ioc 0 T, ∫ x in K, |E t x|) +
      (B*(R^3/α)) * ∑ j, ∫ t in Ioc 0 T, ∫ x in K, |C t j x|^2 :=
  weighted_sum (G:=fun j t x => |C t j x|^2) k (h.through continuous_abs)
    (fun j => ((g j).through continuous_abs).pow 2) _ _

variable {e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

theorem penalty_limit (k : IsCompact K) (b : ScalePath) (i : Fin 6) (B R α : ℝ)
    (u : Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K,
      |driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t) x|) atTop (𝓝 0))
    (v : ∀ j, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K,
      |spinError (speciesPhase r i t) (b.k n) (softRate α (b.δ n)) j x|^2)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K,
      errorTerm r i B R α (b.a n*b.δ n) (b.δ n) t x) atTop (𝓝 0) := by
  have s := tendsto_finsetSum Finset.univ (fun j _ => v j)
  have w := (u.const_mul (2*r.C*B)).add (s.const_mul (B*(R^3/α)))
  simp only [Finset.sum_const_zero,mul_zero,add_zero] at w
  apply w.congr
  intro n
  have c : ContDiff ℝ ∞ (b.k n) := rectangle_smooth _ _
  have a : HasCompactSupport (b.k n) :=
    rectangle_compact (mul_pos (b.window n).1 (b.positive n)) (b.positive n)
  have m := confined_phase r i
  exact (penalty_integral (C:=fun t => spinError (speciesPhase r i t) (b.k n)
    (softRate α (b.δ n))) k (m.drift c a (confined_flow r i))
    (m.spin c a (species_local r i) (softRate_bound α (b.positive n))
      (softRate_smooth _ _).continuous) r.C B R α).symm

/-- The same scales work for all species and any fixed coefficients.
Neither the spatial cutoff bound nor the coefficient in Young's
inequality enters the choice of scales. -/
theorem penalty_path {η R₀ : ℝ} (k : IsCompact K)
    (p : 0 < η) (s : ∀ x ∈ K, ‖x.2‖ ∈ Icc (2*η) R₀) (α : Fin 6 → ℝ) :
    ∃ b : ScalePath, (∀ n, b.δ n < η) ∧ ∀ i B R,
      Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K,
        errorTerm r i B R (α i) (b.a n*b.δ n) (b.δ n) t x) atTop (𝓝 0) := by
  obtain ⟨b,a,h,g⟩ := commutators r k p s α
  exact ⟨b,a,fun i B R => penalty_limit r k b i B R (α i) (h i) (g i)⟩

theorem penalty_sum_limit (k : IsCompact K) (b : ScalePath) (B R α : Fin 6 → ℝ)
    (h : ∀ i, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K,
        errorTerm r i (B i) (R i) (α i) (b.a n*b.δ n) (b.δ n) t x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in K, ∑ i,
      errorTerm r i (B i) (R i) (α i) (b.a n*b.δ n) (b.δ n) t x) atTop (𝓝 0) := by
  have l := tendsto_finsetSum Finset.univ (fun i _ => h i)
  simp only [Finset.sum_const_zero] at l
  apply l.congr
  intro n
  have u (i : Fin 6) := error_confined r i (B i) (R i) (α i)
    (mul_pos (b.window n).1 (b.positive n)) (b.positive n)
  rw [← integral_finsetSum Finset.univ (fun i _ => (u i).time_integral k)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  exact (integral_finsetSum Finset.univ
    (fun i _ => (u i).restricted k (Ioc_subset_Icc_self ht))).symm

/-- The cutoff in the square-energy estimate fixes the spatial set and
provides separation from zero. The first conclusion makes the exact
inverse-cube rate available for every term of the sequence. -/
theorem Budget.penalty_path {h R A U B : ℝ} {χ : Y → ℝ} {u : ℝ → ℝ}
    (c : Budget h R A U B χ u) (α : Fin 6 → ℝ) :
    ∃ b : ScalePath, (∀ n, 2*b.δ n ≤ h) ∧ ∀ i,
      Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in tsupport χ,
        errorTerm r i B R (α i) (b.a n*b.δ n) (b.δ n) t x) atTop (𝓝 0) := by
  have p : 0 < h/2 := half_pos c.band.pos
  have s (x : Y) (z : x ∈ tsupport χ) : ‖x.2‖ ∈ Icc (2*(h/2)) R := by
    rw [show 2*(h/2) = h by ring]
    exact c.range z
  obtain ⟨b,a,l⟩ := Energy.penalty_path r c.band.compact.isCompact p s α
  exact ⟨b,fun n => by linarith [a n],fun i => l i B R⟩

end Energy
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
