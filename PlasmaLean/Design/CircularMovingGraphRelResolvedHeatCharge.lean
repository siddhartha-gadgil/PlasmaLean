/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatVolume
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatCapacity

/-! # The minimum launch energy charged by a one-percent gross passage limit -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open CrossingSize
namespace Measurement
variable (r : Measurement d)


open Rel.Transfer PhotonCost

/-- The measured SI population in any region counts part of the charged launch. -/
theorem stock_le_total :
    Gross.population r.input.state.signals A .electron ≤ Setup.particles r.cells 2 := by
  let n := (r.system.u 2).number 0
  have eq : n = fun z => 10^20 * rawCount (Operation.restore r.cells 0 z) 2 := by
    ext z
    exact Operation.number r.thermal 2 0 z
  have nn : 0 ≤ᵐ[volume] n := by
    filter_upwards with z
    exact nonneg_of_mul_nonneg_right
      ((norm_nonneg _).trans (Gross.Cone.number_speed r.system 2 0 z)) light_pos
  have i : Integrable n := by
    rw [eq]
    exact (Setup.paid r.traces).numbers 2
  change (∫ z in A, n z) ≤ _
  apply (setIntegral_le_integral i nn).trans_eq
  rw [eq]
  rfl

/-- Whole-device lower bounds obtained from just one cell. Volumes are
in cubic metres, populations are numbers of particles and costs are in joules. -/
structure Bill (A : Set Space) : Prop where
  size : 5.132 * 10 ^ 33 < volume.real A
  stock : 5.132 * 10 ^ 53 < Setup.particles r.cells 2
  budget : 4.11 * 10 ^ 39 < Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z

variable (h : d.Preserved y r.cells)
include h

theorem launched (ma : MeasurableSet A) (j : A ⊆ protectedSI v W w Λ)
    (z : 5.132 * 10 ^ 33 < volume.real A) : r.Bill A := by
  have g := r.stock_le_total (A:=A)
  rw [r.stock h ma j,launchShare,mul_one] at g
  have l : 5.132 * 10 ^ 53 < Setup.particles r.cells 2 := by linarith only [z,g]
  refine ⟨z,l,?_⟩
  rw [(Setup.paid r.traces).total,Fusion.keV]
  linarith only [l]

theorem bill (f : range X ⊆ protectedSI v W w Λ) (c : ContDiff ℝ 2 X)
    (ma : MeasurableSet A) (j : A ⊆ protectedSI v W w Λ) (p : r.ElectronCap X A 0.01)
    (a : 0 < volume.real A) (k : Bornology.IsBounded A) (m : frontier A ⊆ X '' angularCell) :
    r.Bill A := by
  have z := r.cell_size h f c ma j p a k m
  exact r.launched h ma j z

theorem sphere_bill (k : v.Fits U δ) (j : ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ))
    (p : r.ElectronCap (Gross.sphereChart ((SI.light*Λ) • U) ρ)
      (ball ((SI.light*Λ) • U) ρ) 0.01) :
    r.Bill (ball ((SI.light*Λ) • U) ρ) := by
  refine r.launched h measurableSet_ball (subset_closure.trans (r.physical_ball h k j)) ?_
  rw [Gross.ball_volume _ j.1.le]
  have g := pow_le_pow_left₀ (by norm_num) (r.sphere_one_percent h k j p) 3
  have l := mul_le_mul_of_nonneg_right Real.pi_gt_d2.le (pow_nonneg j.1.le 3)
  linarith only [g,l]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
