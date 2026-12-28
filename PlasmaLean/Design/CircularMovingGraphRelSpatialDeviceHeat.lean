/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDeviceProtected

/-! # Stored controller heat and radiated energy on the same run -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace


namespace Device

variable {tol : ℝ}

variable {τ b c ε : ℝ} (d : Device τ b)

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}


open Distributed RelBackground

/-- The reservoir is a passive integral of the prescribed local controller
power. Radiation is counted as emitted. The capacity does not vary with the
choice of trajectory, cap or sensors. No reset or cooler is assumed. -/
def Heat (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol) : Prop :=
  ∀ Δ : ℝ, 0 < Δ →
    let D := wallSourceRegion d.v Λ
    let M := provision P Δ
    let q := controller d.a.p P r.cells
    Integrable (capacity D M) ∧
    (∫ z, capacity D M z) ≤ (SI.light*Λ)^3 * volume.real d.W * M ∧
    Source D (ceiling P) q ∧
    Distributed.Passive D q M Δ (temperature D q M) ∧
    ∃ k : MemLp (d.H ∘ Dilation.back Λ) 2 volume, ∀ A : MaxwellGroup.State,
      A = 0 ∨ A = coilState k → ∀ t ∈ Icc (0:ℝ) 10,
        jouleUnit * Every.stored (r.run.run 0).u₀ A r.run.J r.cells t +
          (∫ z, gain D r.input.powers.rad t z) + (∫ z, absorbed D P Δ q t z) =
        jouleUnit * Every.stored (r.run.run 0).u₀ A r.run.J r.cells 0

theorem heat (pl : 0 < Λ) (sep : WallSeparated d.v d.W Λ) (pos : ∀ i, 0 ≤ α i) :
    d.Heat r := by
  intro Δ pd
  have src := (channels r pl).2
  obtain ⟨i,e⟩ := capacity_bound d.wall sep pl (provision_pos P pd)
  exact ⟨i,e,src,install src pd,controller_balance r pl d.field_continuous pos pd⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
