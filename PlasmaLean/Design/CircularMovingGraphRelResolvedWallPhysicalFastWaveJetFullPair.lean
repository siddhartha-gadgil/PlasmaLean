/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetFullFour

/-! # The zero active-exposure face recovers the tritium and helium law -/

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

open LaunchStress Mollifier.Residual

open Onset.Sensor Onset.Skew
variable {δ σ κ : ℝ} {h g : ℝ → ℝ} (D : Set Space) (e : Space)


open Onset.Exposure Spectral

theorem pair_driver (r : Physical d L hi α K) (u v : ℝ≥0∞) {s : ℝ} (p : 0 ≤ s) :
    Full.driver r (exposurePair u v) s = orbitDrive r (exposurePair u v) s := by
  by_cases j : u = ⊤
  · have g : Full.state d (Full.stage (exposurePair u v) s) = Spectral.resting d := by
      funext z
      rw [Spectral.resting]
      by_cases k : z.2.1 = 1
      · rw [ite_eq_left k,Full.state,Finset.sum_eq_single_of_mem Mode.scalar (Finset.mem_univ _)]
        · simp [Full.attenuate,Full.modal,k]
        intro i _ n
        simp [Full.attenuate,n,Full.decay,Full.stage,exposurePair,k,exposures,j]
      rw [ite_eq_right k]
      by_cases w : z.2.1 < 3
      · have y : Full.stage (exposurePair u v) s z.2.1 = Full.realTime 0 0 z.2.1 := by
          simp [Full.stage,exposurePair,k,exposures,show z.2.1 ≠ 4 by omega,Full.realTime]
        have l := Full.state_real (α:=0) d (fun _ => le_rfl) le_rfl
        rw [Spectral.moving,Angular.angular_zero] at l
        rw [← l]
        simp only [Full.state,Full.attenuate,y]
      rw [Full.absent d _ _ w]
      rcases z with ⟨x,i,m⟩
      change ¬i < 3 at w
      have h : i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases h with rfl|rfl|rfl <;> rfl
    rw [Full.driver,Full.force,g,orbitDrive,ite_eq_left (by simp [exposurePair,exposures,j])]
    rfl
  have q : ∀ i, 0 ≤ primary 1 i := by intro i; unfold primary; split <;> norm_num
  have g : Full.state d (Full.stage (exposurePair u v) s) =
      Spectral.orbit d (u.toReal*s) := by
    have e := Full.state_real d q (mul_nonneg (show 0 ≤ u.toReal from ENNReal.toReal_nonneg) p)
    apply Eq.trans _ (show _ = Spectral.orbit d (u.toReal*s) from e)
    refine state_seed d fun i h => ?_
    by_cases k : i = 1
    · simp [k,Full.stage,exposurePair,exposures,j,Full.realTime,primary]
    simp [k,Full.stage,exposurePair,exposures,show i ≠ 4 by omega,Full.realTime,primary]
  rw [Full.driver,Full.force,g,orbitDrive,ite_eq_right (by simp [exposurePair,exposures,j])]
  simp [exposurePair,exposures,Spectral.source]

theorem cubeJet_pair (r : Physical d L hi α K) (m : b.Q ≤ L)
    {A : Fin 6 → ℝ≥0∞} (h : A 0 = 0) (g : A 2 = 0) :
    cubeJet r A = extended r (A 1) (A 4) := by
  have w : cubeJet r A = cubeJet r (exposures (A 1) (A 4)) := by
    refine cubeJet_four r m fun i u v => ?_
    have k : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 := by omega
    rcases k with rfl|rfl|rfl|rfl <;> norm_num [exposures,h,g]
  rw [w]
  change Spectral.term (exposurePair _ _) (chargeUnit ε) L (Full.driver r (exposurePair _ _)) = _
  unfold extended responseAt Spectral.term
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  unfold Spectrum.applyTo
  exact setIntegral_congr_fun measurableSet_Ioc fun s i => by rw [pair_driver r _ _ i.1.le]

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
