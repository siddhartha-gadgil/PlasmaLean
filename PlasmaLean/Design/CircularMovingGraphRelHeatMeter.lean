/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelHeatIntegral
public import PlasmaLean.Design.CircularMovingGraphRelSpatialWallGap

/-! # Physical cooling powers on the actual six-species state -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

open Pulse PhaseData Spatial Cuts
open PlasmaLean.Contract

namespace Distributed

open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/-- Power removed from the complete kinetic and field system, in watts per
cubic metre. The initial fuel energy transferred to daughter species is excluded. -/
def cooling (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell) :=
  Operation.power (Operation.removed b P) u

/-- The uniform SI power ceiling depends only on the reaction parameters. -/
def ceiling (P : Parameters) : ℝ := 10^20 * Fusion.keV * Sensors.limit P

/-- The source splits into the free-free channel and controller channel.
The full reported thermal sink also counts energy still present in daughter particles. -/
theorem cooling_split (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell) :
    cooling b P u = (Operation.powers b P u).rad + Operation.power (Operation.extracted b P) u := by
  funext t z
  simp only [cooling,Operation.powers,Operation.power,Operation.extracted,Pi.add_apply]
  ring

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


variable {Λ : ℝ} {s : Sensors}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable {ε C : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

/-- The common source region is compact for each positive dilation. -/
theorem region_compact (pl : 0 < Λ) : IsCompact (wallSourceRegion v Λ) := by
  rw [wallSourceRegion,← closure_scale (mul_pos light_pos pl)]
  exact (Dilation.scale_compact (mul_pos light_pos pl) v.dom.co).cthickening

/-- Packaged bounds on the actual cells require no new phase size assumption. -/
theorem cells (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :
    Operation.Cells P (P.A+10*N) L r.cells := by
  obtain ⟨_,h⟩ := (r.traces.box 0 0).exists
  exact Operation.cells_of_traces (h.1.trans h.2) r.traces

/-- The total removal rate is a nonnegative bounded physical power supported
inside the common region. The ceiling is uniform in device size and momentum cap. -/
theorem source (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (pl : 0 < Λ) :
    Source (wallSourceRegion v Λ) (ceiling P) (cooling a.p P r.cells) := by
  have d := cells r
  have m := Operation.removed_meter (P:=P) (L:=L) a.p d.nonneg
  refine ⟨region_compact pl,(m.power_bound d).meas,?_,?_⟩
  · intro t z
    have p : (0:ℝ) ≤ 10^20 * Fusion.keV := by norm_num [Fusion.keV]
    have j := m.bound _ (d.si.packed t z)
    exact ⟨mul_nonneg p j.1,mul_le_mul_of_nonneg_left j.2 p⟩
  intro t ht
  filter_upwards [r.collar_cells ht] with z e n
  rw [cooling,Operation.power,(e n).1,m.vacuum,mul_zero]

/-- Both channels are individually nonnegative at every position and time. -/
theorem split_nonneg (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (t : ℝ) (z : Space) :
    0 ≤ r.input.powers.rad t z ∧ 0 ≤ Operation.power (Operation.extracted a.p P) r.cells t z := by
  have d := cells r
  have p : (0:ℝ) ≤ 10^20 * Fusion.keV := by norm_num [Fusion.keV]
  have j := d.si.packed t z
  exact ⟨mul_nonneg p ((Operation.radiation_meter a.p d.nonneg).bound _ j).1,
    mul_nonneg p ((Operation.extracted_meter a.p d.nonneg).bound _ j).1⟩

end Distributed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
