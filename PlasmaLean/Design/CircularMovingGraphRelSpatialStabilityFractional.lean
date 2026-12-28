/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityLedger

/-! # Relative bounds on all three SI launch densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Contract Cuts Rel.Transfer

/-- Relative budgets for D, T and electrons on the physical launch. -/
def Fractional (tol : ℝ) (A O : Set Space) (s : Signals) :=
  ∀ i, ∀ᵐ z, rel tol (O.indicator
    (nominal A (Retain.launchShare i) (Retain.launchShare i)) z) (s.count i 0 z)

theorem Compared.initial {n : ℝ} {z : Rel.Kernel.Zone a c n} {w : Cell}
    (h : Compared tol ((inventory z).cell 0) w) (i : PulseSpecies) :
    rel tol (n*Retain.launchShare i) (rawCount w (position i).castSucc.castSucc) := by
  let j := (position i).castSucc.castSucc
  let x := (inventory z).cell 0
  have t : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have l : Measurements z x 0 := (inventory z).test t
  have e : rawCount x j = n*Retain.launchShare i := by
    have r : Split 0 x := reference_split z
    cases i
    · change rawCount x 0 = n*(1/2)
      rw [r.1,l.electron t]
      ring
    · change rawCount x 1 = n*(1/2)
      rw [r.2,l.electron t]
      ring
    · change rawCount x 2 = n*1
      rw [l.electron t,mul_one]
  have a := Measure.ae_count_iff.mp (L1.integrable_coeFn x).prod_right_ae j
  have b := Measure.ae_count_iff.mp (L1.integrable_coeFn w).prod_right_ae j
  rw [← e,rel,rawCount,rawCount,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono_ae (a.const_mul _) b ((species_ae h j).mono fun _ m => m.1),
    integral_mono_ae b (a.const_mul _) ((species_ae h j).mono fun _ m => m.2)⟩

theorem rel.smul {c d : ℝ} (h : rel tol c d) {a : ℝ} (p : 0 ≤ a) :
    rel tol (a*c) (a*d) := by
  unfold rel
  rw [mul_left_comm,mul_left_comm (1+tol)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 p,mul_le_mul_of_nonneg_left h.2 p⟩

theorem fractional (tr : Traced r u) {s' : SI.System W}
    (th : Spatial.Thermal s' a.p P u) :
    Fractional tol (Dilation.back SI.light ⁻¹' scaledInner v Λ)
      (Dilation.back SI.light ⁻¹' scaledOuter v Λ) (Operation.input s' a.p P u).state.signals := by
  classical
  intro i
  have q : QuasiMeasurePreserving (Dilation.back SI.light) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero Spatial.light_pos.ne')
  filter_upwards [q.ae (compared tr)] with z h
  let w := Dilation.back SI.light z
  let j := (position i).castSucc.castSucc
  have e : (Operation.input s' a.p P u).state.signals.count i 0 z =
      (10:ℝ)^20 * rawCount (u 0 w) j := Operation.number th _ _ _
  rw [e]
  by_cases ho : w ∈ scaledOuter v Λ
  · rw [indicator_of_mem (show z ∈ Dilation.back SI.light ⁻¹' scaledOuter v Λ from ho),nominal]
    by_cases hi : w ∈ scaledInner v Λ
    · rw [piecewise_eq_of_mem _ _ _ (show z ∈ Dilation.back SI.light ⁻¹' scaledInner v Λ from hi)]
      simpa only [one_mul] using ((h.1 hi).initial i).smul (by norm_num : (0:ℝ) ≤ 10^20)
    rw [piecewise_eq_of_notMem _ _ _ (show z ∉ Dilation.back SI.light ⁻¹' scaledInner v Λ from hi)]
    convert ((h.2.1 hi ho).initial i).smul (by norm_num : (0:ℝ) ≤ 10^20) using 1
    ring
  rw [indicator_of_notMem (show z ∉ Dilation.back SI.light ⁻¹' scaledOuter v Λ from ho)]
  have e : rawCount (u 0 w) j = 0 := by
    rw [show u 0 w = 0 from h.2.2 ho,rawCount]
    exact integral_eq_zero_of_ae (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) _)
  simp [rel,e]

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
