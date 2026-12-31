/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetWeighted

/-! # Exact coefficient of the projected secant error -/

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

open Onset.Relaxation
namespace Interior
variable {D : Matched.Seed} {j y : Space} {m l a δ : ℝ}

variable {B : Preparation} {Z : Zone B c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (u₁ : SpatialLaunch Z q R G K Ω Y) {i : Fin 6} {z : Space}

include u₁

theorem balance (g : Angular.Invariant D.packet.f)
    (e : ∀ y, rateKernel Z q Y (unitRate i) z (i,y) =
      -electricMap (Onset.drag D a (Y.scale z) m (Y.current z) y))
    (k : Integrable (weightedKernel Z q Y i (lost s) z)) :
    s⁻¹ • (∫ p, weightedKernel Z q Y i (lost s) z p) + dipoleSlope Z q Y (unitRate i) z =
      -((a * lag D m (Y.scale z) s) • electricMap (Y.current z)) := by
  obtain ⟨v,b⟩ := rate_slice u₁ i z
  let H := fun y => s⁻¹ • weightedKernel Z q Y i (lost s) z y +
    rateKernel Z q Y (unitRate i) z (i,y)
  let P := Relaxation.weighted D a (Y.scale z) m (Y.current z) (deficitWeight s)
  have eq (y : Space) : H y = -electricMap (P y) := by
    simp only [H,P,Relaxation.weighted,weightedKernel,e,deficitWeight,neg_neg,map_smul]
    rw [sub_smul,one_smul,mul_smul,neg_sub,sub_eq_add_neg]
  have h : Integrable H := (k.smul s⁻¹).add v
  have j : Integrable P := by
    refine (Species.readE.integrable_comp h.neg).congr ?_
    filter_upwards with y
    simp only [Pi.neg_apply,eq,neg_neg,read_source]
  have w : Integrable (fun y => s⁻¹ • weightedKernel Z q Y i (lost s) z y) := k.smul s⁻¹
  rw [b,← integral_smul,← integral_add w v]
  change (∫ y, H y) = _
  simp only [eq,integral_neg]
  rw [electricMap.integral_comp_comm j,weighted_exact g j,map_smul]

theorem balance_test (g : Angular.Invariant D.packet.f)
    (e : ∀ y, rateKernel Z q Y (unitRate i) z (i,y) =
      -electricMap (Onset.drag D a (Y.scale z) m (Y.current z) y))
    (k : Integrable (weightedKernel Z q Y i (lost s) z))
    (l : ‖lag D m (Y.scale z) s‖ ≤ η * ‖radialMultiplier D m (Y.scale z)‖)
    (x : Space) :
    ‖⟪x,readE (s⁻¹ • (∫ p, weightedKernel Z q Y i (lost s) z p) +
      dipoleSlope Z q Y (unitRate i) z)⟫‖ ≤
      η * ‖⟪x,readE (dipoleSlope Z q Y (unitRate i) z)⟫‖ := by
  rw [balance u₁ g e k,rate_exact u₁ i z D a m g e]
  simp only [map_neg,map_smul,inner_neg_right,real_inner_smul_right,norm_neg,norm_mul]
  calc
    _ ≤ (‖a‖ * (η * ‖radialMultiplier D m (Y.scale z)‖)) *
        ‖⟪x,readE (electricMap (Y.current z))⟫‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end Interior

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
