/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergyRun

/-! # Energy dissipation between arbitrary observation times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open GraphMetric.Cuts Sample
namespace Every

variable {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {L R M e t : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    {u : ℝ → Space → Cell}

variable (p : Traces b P masses (charges e) rate 10 L R M g x₀ U H J u)


open GraphMetric RelBackground

/-- Electromagnetic and particle energy, with a time-independent offset `A`
in the Maxwell state. The two offsets used below are zero and the coil field. -/
def stored (U A : MaxwellGroup.State) (J : ℝ → MaxwellGroup.State)
    (u : ℝ → Space → Cell) (t : ℝ) :=
  ‖forced U (fun r => -J r) t + A‖^2/2 + particle u t

include p in
/-- Nonnegativity holds for the actual trajectory including every exceptional
slice, by the corresponding pointwise-in-time bound on all cells. -/
theorem particle_nonneg (t : ℝ) : 0 ≤ particle u t := by
  apply integral_nonneg
  intro x
  apply integral_nonneg_of_ae
  filter_upwards [p.box t x] with y h
  exact mul_nonneg h.1 (Real.sqrt_nonneg _)

/-- Both versions of the measured energy dissipate exactly the same amount
on any closed subinterval. Consequently each is nonincreasing. -/
theorem EnergyBalance.window (q : EnergyBalance b P u x₀ U H J) :
    ∃ h : MemLp H 2 volume, ∀ A : MaxwellGroup.State, A = 0 ∨ A = coilState h →
      (∀ s ∈ Icc (0:ℝ) 10, ∀ t ∈ Icc (0:ℝ) 10,
        stored U A J u t + (∫ r in s..t, removed b P u r) = stored U A J u s) ∧
      AntitoneOn (stored U A J u) (Icc 0 10) := by
  obtain ⟨h,c⟩ := q.total
  refine ⟨h,?_⟩
  intro A hA
  have e : ∀ t ∈ Icc (0:ℝ) 10, stored U A J u t +
      (∫ r in (0:ℝ)..t, removed b P u r) = ‖U + A‖^2/2 + particle u 0 := by
    rcases hA with rfl|rfl
    · simpa only [stored,add_zero] using q.balance
    exact c
  have w : ∀ s ∈ Icc (0:ℝ) 10, ∀ t ∈ Icc (0:ℝ) 10,
      stored U A J u t + (∫ r in s..t, removed b P u r) = stored U A J u s := by
    intro s hs t ht
    have j := q.loss_integrable
    have g : Icc (0:ℝ) 10 = uIcc 0 10 := (uIcc_of_le (by norm_num)).symm
    have a := intervalIntegral.integral_add_adjacent_intervals
      (j.mono_set (uIcc_subset_uIcc left_mem_uIcc (g ▸ hs)))
      (j.mono_set (uIcc_subset_uIcc (g ▸ hs) (g ▸ ht)))
    linarith only [a,e s hs,e t ht]
  refine ⟨w,?_⟩
  intro s hs t ht st
  rw [← w s hs t ht]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg st
    (fun r _ => (q.loss_finite r).2))


end Every
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
