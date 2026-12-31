/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetIdle

/-! # Uniform fixed-launch regular remainder on a four-rate clock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

/-- The clock reads only the three launched species and fast helium.
Fast tritium and helium may be much faster than both active dipoles. -/
def four (α : Fin 6 → ℝ) := max (1 + α 0 + α 2) (max (α 1) (α 4))

theorem four_one (h : ∀ i, 0 ≤ α i) : 1 ≤ four α :=
  ((le_add_of_nonneg_right (h 0)).trans (le_add_of_nonneg_right (h 2))).trans (le_max_left ..)

theorem four_slot (h : ∀ i, 0 ≤ α i) {i : Fin 6} (u : i ≠ 3) (v : i ≠ 5) :
    α i ≤ four α := by
  have l : 1+α 0+α 2 ≤ four α := le_max_left ..
  have r : max (α 1) (α 4) ≤ four α := le_max_right ..
  fin_cases i
  · exact ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (h 2))).trans l
  · exact (le_max_left ..).trans r
  · exact (le_add_of_nonneg_left (add_nonneg zero_le_one (h 0))).trans l
  · exact False.elim (u rfl)
  · exact (le_max_right ..).trans r
  exact False.elim (v rfl)

/-- Uniform absolute error on the regular part. There is no bound on
the exposure of slots 3 and 5. All four remaining rates are allowed to
be arbitrarily large, subject to the displayed observation time. -/
theorem shifted_four (r₀ : Physical d L hi a K₀) (h : b.Q ≤ L) (p : 0 < η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    ∀ {K : ℝ} (r : Physical d L hi α K), ∀ t > (0:ℝ), four α*t ≤ c →
      ‖(t^2)⁻¹ • regular r t - jet r₀ 0 0‖ ≤ η := by
  by_contra! n
  let z (k : ℕ) := 1 / ((k:ℝ)+1)
  have l (k : ℕ) : z k ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold z; positivity,one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_left (Nat.cast_nonneg k)) |>.trans_eq (div_one _)⟩
  have m : Tendsto z atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose α j K r t u g e using fun k => n (z k) (l k)
  have w k := (le_mul_of_one_le_left (u k).le (four_one (j k))).trans (g k)
  have b := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds m
    (fun k => (u k).le) w
  let y k := (t k)⁻¹
  have v : Tendsto y atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨b,Eventually.of_forall u⟩)
  obtain ⟨a,φ,k,i⟩ := Spectral.extract y α (fun k => inv_pos.mpr (u k)) j v
  have o (f : Fin 6) (p : f ≠ 3) (q : f ≠ 5) :
      Tendsto (fun n => α n f / y n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds m ?_ ?_
    · exact fun n => div_nonneg (j n _) (inv_pos.mpr (u n)).le
    intro n
    dsimp only [y]
    rw [div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right (four_slot (j n) p q) (u n).le).trans (g n)
  obtain ⟨k,w⟩ := (i.idle r₀ h (fun f x y => (o f x y).comp k.tendsto_atTop) p).exists
  exact (e (φ k)).not_ge (by simpa [y] using w (r (φ k)))

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
