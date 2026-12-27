/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelThermal

/-! # Calibrated mixtures and sharp thermal margins for the relativistic cells -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

/-- Electron mixture with target pressure moment u, using endpoint moments 13 and 31. -/
def mix (u low high : ℝ) : ℝ := (1-(u-13)/18)*low + (u-13)/18*high

/-- The prescribed mixture gives the target pressure moment exactly. -/
theorem mix_target (u : ℝ) : mix u 13 31 = u := by
  unfold mix
  ring

/-- The two support windows give a single affine deficit bound as a function of u. -/
theorem mix_deficit {u low high : ℝ} (hu : u ∈ Icc 13 31)
    (hl : Observation 510 24 13 low) (hh : Observation 510 55 31 high) :
    u - mix u low high ≤ mix u (13*(24/534)) (31*(55/565)) := by
  have l := mul_le_mul_of_nonneg_left hl.deficit
    (by linarith only [hu.2] : 0 ≤ 1-(u-13)/18)
  have h := mul_le_mul_of_nonneg_left hh.deficit
    (by linarith only [hu.1] : 0 ≤ (u-13)/18)
  unfold mix
  linarith only [l,h]

/-- Simultaneous bounds for the electron temperature and thermal inventory measured
with physical velocities. Retaining the fast pressure term in the bound on u is
essential here. The homogeneous mean velocities are assumed to vanish. -/
theorem sharp_diagnostics {u w low high ion : ℝ}
    (fast : w ∈ Ico 0 7.81) (floor : 16.74 < u) (coupled : u ≤ 30.035-w)
    (hl : Observation 510 24 13 low) (hh : Observation 510 55 31 high)
    (hi : Observation 1875000 200 (48-w-u) ion) :
    10.4334 < 2/3*mix u low high ∧ 38.3534 < ion + mix u low high := by
  have inside : u ∈ Icc 13 31 := by constructor <;> linarith only [floor,coupled,fast.1]
  have d := mix_deficit inside hl hh
  unfold mix at d ⊢
  constructor
  · linarith only [d,floor]
  · linarith only [d,coupled,fast.2,hi.deficit,floor]

/-- Physical pressure stocks in keV per initial electron. The cumulative loss here
is the fuel pressure moment removed by reactions. It differs from the kinetic loss
in the lab energy ledger. The kinetic equations must supply these stock estimates. -/
structure PressureStock where
  launchFuel : ℝ
  burn : ℝ
  loss : ℝ
  ash : ℝ
  ashMean : ℝ
  fast : ℝ
  launch_bound : launchFuel ∈ Ioc 22.49 22.5
  events : burn ∈ Ico 0 0.0652
  removed : loss ∈ Icc (7.99*burn) (181/40)
  retained : ash ∈ Icc 0 burn
  ash_bound : ashMean ∈ Icc 0 22.5
  fast_bound : fast ∈ Ico 0 7.81

namespace PressureStock

variable (s : PressureStock)

/-- Total thermal ion pressure moment, including slow ash. -/
def ions : ℝ := s.launchFuel - s.loss + s.ashMean*s.ash

/-- Target electron pressure moment, excluding the fast alpha reservoir. -/
def electron : ℝ := 48 - s.launchFuel + s.loss - s.fast - s.ashMean*s.ash

/-- Pressure inventory of the actual mixture and charged stocks. -/
theorem inventory : s.ions + mix s.electron 13 31 + s.fast = 48 := by
  rw [mix_target,ions,electron]
  ring

/-- Electron bounds retaining the dependence on fast pressure. -/
theorem range : 16.74 < s.electron ∧ s.electron ≤ 30.035-s.fast := by
  have a := mul_le_mul s.ash_bound.2 s.retained.2 s.retained.1 (by norm_num)
  have b := mul_nonneg s.ash_bound.1 s.retained.1
  unfold electron
  constructor <;> linarith only [a,b,s.events.2,s.removed.1,s.removed.2,
    s.launch_bound.1,s.launch_bound.2,s.fast_bound.2]

/-- Both mixture weights are strictly positive. -/
theorem weights : (s.electron-13)/18 ∈ Ioo (0:ℝ) 1 := by
  constructor <;> linarith only [s.range.1,s.range.2,s.fast_bound.1]

/-- The full physical velocity diagnostic passes both margins, using the pressure
stock inequalities and measured electron and ion moments. -/
theorem diagnostics {low high ion : ℝ} (hl : Observation 510 24 13 low)
    (hh : Observation 510 55 31 high) (hi : Observation 1875000 200 s.ions ion) :
    10.43 < 2/3*mix s.electron low high ∧ 38.35 < ion + mix s.electron low high := by
  have eq : s.ions = 48-s.fast-s.electron := by
    rw [ions,electron]
    ring
  rw [eq] at hi
  obtain ⟨t,w⟩ := sharp_diagnostics s.fast_bound s.range.1 s.range.2 hl hh hi
  constructor <;> linarith only [t,w]

/-- Pressure in pascals of the whole charged mixture at launch density n. -/
def pascal (n : ℝ) : ℝ := 2/3*(s.ions + mix s.electron 13 31 + s.fast)*Fusion.keV*n

/-- The pressure is constant through the homogeneous burn. -/
theorem pascal_eq (n : ℝ) : s.pascal n = 32*Fusion.keV*n := by
  rw [pascal,s.inventory]
  ring

/-- The new core and shell values and the strictly positive pressure jump in pascals. -/
theorem pressure_gap (a b : PressureStock) :
    a.pascal (10^20) = 512696.52288 ∧ b.pascal (9*10^19) = 461426.870592 ∧
    0 < a.pascal (10^20) - b.pascal (9*10^19) := by
  norm_num [pascal_eq,Fusion.keV]

end PressureStock

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
