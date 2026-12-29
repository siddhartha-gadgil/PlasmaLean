/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePerformance
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinDiluteFamily

/-! # Pay the photon debit in the extended physical pulse -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Dilute


open Bath.Burn.Rel.Einstein Grey

variable {tol : ℝ}

variable {τ b c a : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 (Gyro.epsVac/a^2)
      (MeteredRun d.v d.H x y (Gyro.epsVac/a^2) P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

open Conduction

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}
open Brightness PhotonCost Device

/-- The measured startup account is scaled before adding the
physical photon integral over the enlarged launch volume. -/
def Paid (a : ℝ) (g : Geometry) (h : PulseHistory 10) (fee : ℝ) : Prop :=
  ∃ ha : 0 < a^2, ∃ cost : ℝ, ∃ hc : 0 ≤ cost,
    let w := history (a^2) (addDebit h cost hc)
    0 < fee ∧
    (w.startupAbsorbed : ℝ) = ((history (a^2) h).startupAbsorbed : ℝ) + fee ∧
    FinitePulsePerformance (target ha (spatialTarget g)) w

theorem paid {m : Medium} {q : Space → ℝ} {h : PulseHistory 10}
    (f : d.DiluteRun a r ρ m q p h) (ha : 1 ≤ a) :
    Paid a p.labels.cuts.geometry h (d.diluteDebit a ρ Λ q (p.U 1)) := by
  have pa := f.positive
  have pk : 0 < a^2 := by positivity
  obtain ⟨w,u⟩ := f.budget
  refine ⟨pk,_,w.positive.le,?_,?_,performance pk (one_le_pow₀ ha) u⟩
  · rw [f.debit]
    exact mul_pos (by positivity) w.positive
  have hs (c : ℝ) (nn : 0 ≤ c) :
      ((addDebit h c nn).startupAbsorbed : ℝ) = (h.startupAbsorbed : ℝ) + c := rfl
  simp only [history,hs,NNReal.coe_mul,NNReal.coe_pow,Real.coe_toNNReal _ pk.le,
    f.debit]
  ring

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
