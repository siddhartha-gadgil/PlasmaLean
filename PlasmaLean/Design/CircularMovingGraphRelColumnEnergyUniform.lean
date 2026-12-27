/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyPath

/-! # An annular estimate uniform in the inner and spatial cutoffs -/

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

variable {N J Λ F : ℝ} {rate : Fin 6 → ℝ}

def constant (J N F R : ℝ) (rate : Fin 6 → ℝ) :=
  2 * (F*J^2 + T*((∑ i, bulkCost r i N R (rate i))*F) + 1)

theorem bulk_le (n : 0 ≤ N) (pos : ∀ i, 0 ≤ rate i) (u : 0 ≤ R) (i : Fin 6) :
    0 ≤ bulkCost r i N R (rate i) := by
  have c : 0 ≤ r.C := (norm_nonneg _).trans (species_bound r i 0 0)
  have v := pos i
  unfold bulkCost
  positivity

theorem constant_pos (J : ℝ) (n : 0 ≤ N) (f : 0 ≤ F)
    (pos : ∀ i, 0 ≤ rate i) (u : 0 ≤ R) : 0 ≤ constant r J N F R rate := by
  have l := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => bulk_le r n pos u i)
  have v := r.pt
  unfold constant
  positivity

theorem constant_bound (J : ℝ) (n : 0 ≤ N) (f : 0 ≤ F) (l : 1 ≤ Λ)
    (pos : ∀ i, 0 ≤ rate i) (u : 0 ≤ R) (i : Fin 6) :
    2 * (F*Λ * J^2 + T * (bulkCost r i N R (rate i) * (F*Λ)) + 1) ≤
      constant r J N F R rate * Λ := by
  have k := Finset.single_le_sum (f:=fun j => bulkCost r j N R (rate j))
    (fun j _ => bulk_le r n pos u j) (Finset.mem_univ i)
  have t := r.pt
  have w := zero_le_one.trans l
  unfold constant
  linear_combination 2 * T * F * Λ * k + 2 * l

def within (C : ℝ) (χ : Y → ℝ) (u : ℝ → ℝ) (rate : Fin 6 → ℝ)
    (b : ScalePath) : Prop :=
  ∀ᶠ n in atTop, ∀ i, (∫ t in Ioc 0 T,
      rateIntegral r i (rate i) (b.a n*b.δ n) (b.δ n) (Change.Harmonic.weight χ u) t) ≤ C

theorem joint_bound (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (q : ∀ i z p, ‖Q i z p‖ ≤ N) (c : Budget h R A (F*Λ) B χ u)
    (w : ∀ i, velocityLimit e M P D T par i ≤ A) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (lm : ∀ y, l.val y ≤ J) (rm : ∀ y, r₀.val y ≤ J)
    (f : 0 ≤ F) (v : 1 ≤ Λ) (b : ScalePath)
    (m : ∀ n, 2*b.δ n ≤ h) (reg : Regular r rate (tsupport χ) b) :
    within r (constant r J N F R rate * Λ) χ u rate b := by
  rw [within,eventually_all]
  intro i
  exact (along_path r src q i c (w i) (p i) (law i) lm rm b m reg).mono
    fun _ hx => hx.trans (constant_bound r J ((norm_nonneg _).trans (q i 0 0))
      f v p c.band.bound i)

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
