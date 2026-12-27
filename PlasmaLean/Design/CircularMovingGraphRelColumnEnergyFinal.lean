/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnEnergyUniform

/-! # The two weighted angular estimates for the realized line solution -/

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

theorem speed_bound (e M P D T : ℝ) (par : Parameters) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i, velocityLimit e M P D T par i ≤ A := by
  have m (i : Fin 6) : 0 ≤ velocityLimit e M P D T par i := le_max_of_le_left zero_le_one
  exact ⟨∑ i, velocityLimit e M P D T par i, Finset.sum_nonneg fun i _ => m i,
    fun i => Finset.single_le_sum (fun j _ => m j) (Finset.mem_univ i)⟩

theorem log_lower {ε : ℝ} (p : 0 < ε) (v : ε ≤ 1) : 1 ≤ 1 + log (1/ε) :=
  le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ p).mpr (by simpa using v)))

/-- At fixed target annulus a single sequence controls the dissipation
for all six species and both radial weights. The constant is independent
of the target inner radius, normal interval, and regularization ε.
No derivatives of the unmollified weak solution occur. -/
theorem uniform (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3) (size : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ Z₀ d₀ : ℝ, 0 < d₀ →
      ∃ (h : ℝ) (χ : Y → ℝ) (b : ScalePath),
        Annulus h (2*R) χ ∧ (∀ x, χ x ≤ 1) ∧
        (∀ x : Y, |x.1| ≤ Z₀ → d₀ ≤ ‖x.2‖ → ‖x.2‖ ≤ R → χ x = 1) ∧
        (∀ n, 2*b.δ n ≤ h) ∧ Regular r rate (tsupport χ) b ∧
        within r (C * (1 + log (1/ε))) χ (singular ε) rate b ∧
        within r (C * (1 + log (1/ε))) χ (fun z => z⁻¹) rate b := by
  obtain ⟨Q,src⟩ := source_rep r.solution.bounds d
  obtain ⟨N,pn,q⟩ := src.bound
  obtain ⟨J,lm,rm⟩ := Translate.seedProfile_uniform l r₀
  obtain ⟨V,pv,w⟩ := speed_bound e M P D T par
  obtain ⟨F,pf,cuts⟩ := Radial.cutoffs size pv
  have g : 0 ≤ 2*R := by linarith
  refine ⟨_,constant_pos r J pn pf p g,fun ε pe le Z₀ d₀ pd => ?_⟩
  obtain ⟨h,χ,_,c,k,v,a,o⟩ := cuts pe le Z₀ d₀ d₀ pd pd
  have n (y : ℝ) (py : 0 ≤ y) : 0 ≤ singular ε y :=
    div_nonneg (Compensated.wp ε y) py
  obtain ⟨_,j⟩ := Budget.exists_bound c (inverse_profile ε) n a
  obtain ⟨_,l₀⟩ := Budget.exists_bound c floor_profile (fun _ u => inv_nonneg.mpr u) o
  obtain ⟨b,m,s⟩ := regular r j rate
  have u := log_lower pe le
  exact ⟨h,χ,b,c,k,v,m,s,joint_bound r src q j w p law lm rm pf u b m s,
    joint_bound r src q l₀ w p law lm rm pf u b m s⟩

end Energy

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
