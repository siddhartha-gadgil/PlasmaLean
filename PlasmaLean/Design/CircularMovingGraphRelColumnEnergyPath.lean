/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyEstimate
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyRecover

/-! # Dissipation on the common sequence of smoothing scales -/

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

open Translate

structure Regular (α : Fin 6 → ℝ) (S : Set Y) (b : ScalePath) : Prop where
  drift : ∀ i, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in S,
      |driftError (speciesPhase r i t) (b.k n) (speciesFlow r i t) x|) atTop (𝓝 0)
  spin : ∀ i j, Tendsto (fun n => ∫ t in Ioc 0 T, ∫ x in S,
      |spinError (speciesPhase r i t) (b.k n) (softRate (α i) (b.δ n)) j x|^2)
      atTop (𝓝 0)

theorem regular (c : Budget h R A K B χ u) (α : Fin 6 → ℝ) :
    ∃ b : ScalePath, (∀ n, 2*b.δ n ≤ h) ∧ Regular r α (tsupport χ) b := by
  have p : 0 < h/2 := half_pos c.band.pos
  have w : ∀ x ∈ tsupport χ, ‖x.2‖ ∈ Icc (2*(h/2)) R := by
    rw [show 2*(h/2) = h by ring]
    exact fun _ hx => c.range hx
  obtain ⟨b,z,l,m⟩ := commutators r c.band.compact.isCompact p w α
  exact ⟨b,fun n => by linarith [z n],l,m⟩

variable {N J : ℝ} {rate : Fin 6 → ℝ}

theorem along_path (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (q : ∀ i z p, ‖Q i z p‖ ≤ N) (i : Fin 6) (c : Budget h R A K B χ u)
    (w : velocityLimit e M P D T par i ≤ A) (p : 0 ≤ rate i)
    (law : ∀ s, 0 < s → angle i s = rate i/s^3)
    (lm : ∀ y, l.val y ≤ J) (rm : ∀ y, r₀.val y ≤ J)
    (b : ScalePath) (m : ∀ n, 2*b.δ n ≤ h) (v : Regular r rate (tsupport χ) b) :
    ∀ᶠ n in atTop, (∫ t in Ioc 0 T,
      rateIntegral r i (rate i) (b.a n*b.δ n) (b.δ n) (Change.Harmonic.weight χ u) t) ≤
        2 * (K * J^2 + T * (bulkCost r i N R (rate i) * K) + 1) := by
  rcases p.eq_or_lt with o|pos
  · have g : 0 ≤ K :=
      (integral_nonneg (Change.Harmonic.weight_pos c.band c.profile)).trans c.costs.2.1
    have pc : 0 ≤ r.C := (norm_nonneg _).trans (species_bound r i 0 0)
    have pn : 0 ≤ N := (norm_nonneg _).trans (q i 0 0)
    have pt := r.pt
    filter_upwards with n
    simp only [← o,rateIntegral,dissipation,zero_div,mul_zero,zero_mul,integral_zero,
      bulkCost,div_zero]
    positivity
  have z := penalty_limit r c.band.compact.isCompact b i B R (rate i) (v.drift i) (v.spin i)
  filter_upwards [z.eventually (gt_mem_nhds zero_lt_one)] with n hn
  apply (dissipation_bound r src q i c w pos law lm rm (mul_pos (b.window n).1 (b.positive n))
    (b.positive n) (m n)).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hn.le) (by norm_num)

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
