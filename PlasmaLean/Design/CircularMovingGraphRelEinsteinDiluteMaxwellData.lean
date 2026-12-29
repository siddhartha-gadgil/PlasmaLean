/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteFamily

/-! # Weak Maxwell equations in the physical vessel and clock -/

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
open scoped ContDiff ENNReal


namespace DiluteMaxwell

open Bath.Burn.Rel.Einstein Grey

open Fields.QSRank Discrepancy.Rays.Maxwell
open scoped Interval

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {pr : Rel.Kernel.Preparation} {a c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone pr c 1} {y : Rel.Kernel.Zone pr c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open MeteredRun
open MaxwellGroup Discrepancy.Rays.Maxwell.Actual


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

abbrev Field := ℝ → Space → Space

def vessel (a Λ : ℝ) (W : Set Space) : Set Space :=
  Dilation.back (a^2) ⁻¹' (Dilation.back (SI.light*Λ) ⁻¹' W)

def rescale (a : ℝ) (X : Field) : Field :=
  fun t z => (a^2)⁻¹ • X (t/a^2) ((a^2)⁻¹ • z)

def electric (a : ℝ) (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :=
  rescale a r.system.E

def magnetic (a : ℝ) (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :=
  rescale a r.system.B

def current (a : ℝ) (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :=
  rescale a (Conduction.densitySI r)

def charge (a : ℝ) (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) :=
  fun t z => (a^2)⁻¹ * r.input.state.charge (t/a^2) ((a^2)⁻¹ • z)

structure Probe (D : Set Space) (A : ℝ × Space → Space) : Prop where
  reg : ContDiff ℝ 1 A
  compact : HasCompactSupport A
  support : ∀ p ∈ tsupport A, p.2 ∈ D

/-- Distributional ∂ₜX = curl Y − J. All time faces are included,
and vector tests can vary in both space and time. -/
def Evolves (D : Set Space) (T : ℝ) (X Y J : Field) :=
  ∀ t ∈ Icc 0 T, ∀ A, Probe D A →
    (∫ z, ⟪X t z,A (t,z)⟫) - (∫ z, ⟪X 0 z,A (0,z)⟫) =
      ∫ u in Ioc 0 t, ∫ z,
        ⟪X u z,Actual.dt A (u,z)⟫ + ⟪Y u z,fieldCurl (fun y => A (u,y)) z⟫ - ⟪J u z,A (u,z)⟫

structure Equations (a : ℝ) (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) : Prop where
  ampere : Evolves (vessel a Λ W) (a^2*10) (electric a r)
    (SI.light^2 • magnetic a r) (Gyro.epsVac⁻¹ • current a r)
  faraday : Evolves (vessel a Λ W) (a^2*10) (magnetic a r) (-(electric a r)) 0
  electricGauss : Cuts.Gauss (vessel a Λ W) (a^2*10) Gyro.epsVac (charge a r) (electric a r)
  magneticGauss : Cuts.Gauss (vessel a Λ W) (a^2*10) Gyro.epsVac 0 (magnetic a r)

/-- All slots use the same density conversion, including fast helium
and the uncharged slot. -/
theorem current_eq (a : ℝ) (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (t : ℝ) (z : Space) :
    current a r t z = ∫ p : Species.Momentum,
      ((10^20/a^2) * (r.phase (t/a^2) ((a^2)⁻¹ • z)) p * charges 1.602176634e-19 p.1) •
        SI.light • Average.V (masses p.1) p.2 ∂Species.μ := by
  unfold current rescale Conduction.densitySI
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  rw [smul_smul,show ∀ y c : ℝ, (a^2)⁻¹ * (10^20*y*c) = 10^20/a^2*y*c by intros; ring]
  rfl

theorem charge_eq (a : ℝ) (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)
    (t : ℝ) (z : Space) :
    charge a r t z = 1.602176634e-19 * (10^20/a^2) *
      Every.net 1 (r.phase (t/a^2) ((a^2)⁻¹ • z)) := by
  unfold charge MeteredRun.input
  rw [Every.si_charge r.certified.thermal]
  unfold MeteredRun.phase Operation.restore Spatial.back
  ring

end DiluteMaxwell
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
