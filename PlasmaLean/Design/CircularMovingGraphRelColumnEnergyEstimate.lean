/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyInequality
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyTime
public import PlasmaLean.Design.CircularMovingGraphRelColumnTranslateInitial

/-! # Weighted angular dissipation with explicit smoothing errors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Energy

open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {h R A K B a b α : ℝ} {χ : Y → ℝ} {u : ℝ → ℝ}
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ}

variable {N J : ℝ}

theorem launch_bound (i : Fin 6) (c : Budget h R A K B χ u)
    (lm : ∀ y, l.val y ≤ J) (rm : ∀ y, r₀.val y ≤ J)
    (pa : 0 < a) (pb : 0 < b) {v : ℝ} (j : v ≤ 1)
    (g : Integrable (fun x =>
      Change.Harmonic.weight χ u x * (v * (averagedStart l r₀ Z i a b x)^2))) :
    (∫ x, Change.Harmonic.weight χ u x * (v * (averagedStart l r₀ Z i a b x)^2)) ≤
      K * J^2 := by
  apply (integral_mono g (c.costs.1.mul_const (J^2)) ?_).trans
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right c.costs.2.1 (sq_nonneg _)
  intro x
  apply mul_le_mul_of_nonneg_left _ (Change.Harmonic.weight_pos c.band c.profile x)
  have b₀ : ‖averagedStart l r₀ Z i a b x‖ ≤ J :=
    Translate.seed_start_bound lm rm Z i pa pb x
  rw [Real.norm_eq_abs] at b₀
  exact (mul_le_of_le_one_left (sq_nonneg _) j).trans
    (sq_le_sq.mpr (b₀.trans (le_abs_self _)))

theorem dissipation_bound (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (q : ∀ i z p, ‖Q i z p‖ ≤ N) (i : Fin 6) (c : Budget h R A K B χ u)
    (w : velocityLimit e M P D T par i ≤ A) (p : 0 < α)
    (law : ∀ s, 0 < s → angle i s = α/s^3)
    (lm : ∀ y, l.val y ≤ J) (rm : ∀ y, r₀.val y ≤ J)
    (pa : 0 < a) (pb : 0 < b) (m : 2*b ≤ h) :
    let W := Change.Harmonic.weight χ u
    (∫ t in Ioc 0 T, rateIntegral r i α a b W t) ≤
      2 * (K * J^2 + T * (bulkCost r i N R α * K) +
        ∫ t in Ioc 0 T, ∫ x in tsupport χ, errorTerm r i B R α a b t x) := by
  intro W
  have j := (dissipation_int r c i α pa pb m).1
  have z := (error_confined r i B R α pa pb).time_integral c.band.compact.isCompact
  apply energy_time r.pt j z
  intro ψ ps end₀ bounded
  have dW : ContDiff ℝ 1 W :=
    (Change.Harmonic.weight_smooth c.band c.profile.smooth).of_le (by simp)
  have l₀ (x) (p₀ : W x ≠ 0) : 2*b ≤ ‖x.2‖ :=
    m.trans (c.range (Budget.supported p₀)).1
  obtain ⟨g,τ,eq⟩ := realized_square r src i law pa pb ps end₀ dW
    (weight_compact c.band u) c.radial l₀
  refine ⟨_,τ,?_,fun t ht => cost_bound r src q i c w p pa pb m ht (bounded t ht)⟩
  rw [eq]
  exact neg_le_neg (launch_bound i c lm rm pa pb (bounded 0 ⟨le_rfl,r.pt.le⟩).1.2 g)

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
