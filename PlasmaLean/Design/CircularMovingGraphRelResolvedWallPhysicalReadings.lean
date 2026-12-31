/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalDomain
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalUniform

/-! # Equality of the free and vessel readings on every physical subregion -/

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
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {r : Measurement d} {s : SI.System univ}

/-- Pointwise-in-position equality of the two measured momentum laws.
No choice of values on the boundary of a momentum aperture is involved. -/
theorem Global.phase (g : Global r s) (i : Fin 4) (t : ℝ) (a : Space) :
    SI.phase (s.u i) t a = SI.phase (r.system.u i) t a := by
  rw [Operation.phase g.thermal,Operation.phase r.thermal]

/-- A uniform density bound for the all-space phase. -/
theorem Global.number (g : Global r s) (i : Fin 4) (z : ℝ × Space) :
    Occupation.Variable.number s i z ≤ 10^20 * phaseCap b.P b.N L := by
  obtain ⟨t,a⟩ := z
  have h := Magnetic.uniform_number r i (t,a)
  simp only [Occupation.Variable.number,Function.uncurry_apply_pair,SI.phase_number,g.phase] at h ⊢
  exact h

/-- Every snapshot agrees as a measure, even for times chosen after
the measurement. -/
theorem Global.sample_eq (g : Global r s) (D : Set Space) (i : Fin 4) (t : ℝ) :
    Gross.Tree.Kinetic.sample D s i t = Gross.Tree.Kinetic.sample D r.system i t := by
  ext A m
  rw [← lintegral_indicator_one m,← lintegral_indicator_one m (μ := Gross.Tree.Kinetic.sample D r.system i t),
    Crossing.snapshot _ _ _ _ (measurable_one.indicator m),
    Crossing.snapshot _ _ _ _ (measurable_one.indicator m)]
  simp_rw [g.phase]

/-- Equality of occupied phase measures on every regular set. -/
theorem Global.occupied_eq (g : Global r s) (a : Cuts.Regular D) (i : Fin 4) :
    occupied D s i 0 10 = occupied D r.system i 0 10 := by
  ext A m
  rw [← lintegral_indicator_one m,← lintegral_indicator_one m (μ := occupied D r.system i 0 10),
    Renewal.full_occupation a _ _ (measurable_one.indicator m),
    Renewal.full_occupation a _ _ (measurable_one.indicator m)]
  simp_rw [g.sample_eq]

/-- Active momentum bound with the original kinetic cutoff. -/
theorem Global.support (g : Global r s) (a : Cuts.Regular D) (i : Fin 4) :
    ∀ᵐ z ∂occupied D s i 0 10, ‖z.2.2‖ ≤ L := by
  rw [g.occupied_eq a i]
  exact occupied_support r a i

/-- The gated gain and removal measured on the global system inherit
the same electron population bound and the exact electron balance. -/
theorem Global.gate (g : Global r s) :
    WallBirth.Inheritance s (WallBirth.bound b.P) ∧ WallBirth.Balance s :=
  ⟨WallBirth.inheritance g.thermal r.packed_cells,WallBirth.balance g.thermal r.packed_cells⟩

/-- One set of all-space Brownian laws per measured evolution. All four
thermal slots use the same observation domain, independent of the wall
gap, with both the chamber radius and the length threshold fixed before
the rates are chosen. -/
theorem simultaneous (b : Family J x (Spatial.chargeUnit ε) M 10)
    (ql : b.Q < L) (hi : Rel.Collision.A+7000 ≤ F) :
    ∃ R > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ {α : Fin 6 → ℝ}, (∀ i, 0 ≤ α i) →
      ∀ {w : ℝ} {W S} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}
        (r : Measurement d), ∃ s : SI.System univ, Global r s ∧ (∀ i, (s.u i).R = R) ∧
          ∃ Q : Fin 4 → Measure Book, ∀ i, ∃ B, WeakSDE (domain b.R Λ) s i (Q i) B := by
  obtain ⟨R,p,j⟩ := uniform b ql hi
  refine ⟨R,p,?_⟩
  filter_upwards [j] with Λ q α n w W S d
  intro r
  obtain ⟨s,g,h⟩ := q n r
  choose Q B u using fun i => g.law i (n _)
  exact ⟨s,g,h,Q,fun i => ⟨B i,u i⟩⟩

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
