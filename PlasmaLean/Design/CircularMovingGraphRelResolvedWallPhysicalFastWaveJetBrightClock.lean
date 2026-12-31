/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetBrightLower

/-! # A sharp reciprocal time scale for high absolute SI coefficients -/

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


/-- The threshold M applies to the unnormalized fourth-order
coefficient of the measured SI energy. The auxiliary fitted coefficient
U can be chosen after the entire interval has been seen. -/
def BrightWindow (d : Loaded b W S w Λ) (L : ℝ) (hi : Rel.Collision.A+7000 ≤ F)
    (η M C c : ℝ) (D : Set Space) : Prop :=
  ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
  ∀ {K} (r : Physical d L hi α K), ∀ e : Space, ‖e‖ = 1 →
    let H := Sensor.price D e (coefficient r (α 0) (α 2))
    M ≤ H →
    Tritium.Fits (polarized r D e) H η (c/(1+α 0+α 2)) ∧
    ∀ U T : ℝ, T ≤ 10 → Tritium.Fits (polarized r D e) U η T → T ≤ C/(1+α 0+α 2)

theorem bright_clock (r₀ : Physical d L hi a K₀) (p : b.Q ≤ L) (j : η ∈ Ioo (0:ℝ) 1) :
    ∃ M > (0:ℝ), ∃ C > (0:ℝ),
      (∀ D : Set Space, MeasurableSet D →
        ∃ c ∈ Ioc (0:ℝ) 1, BrightWindow d L hi η M C c D) ∧
      ∀ δ > (0:ℝ), ∃ c ∈ Ioc (0:ℝ) 1, ∀ D : Set Space, MeasurableSet D →
        Sensor.rim v w Λ δ ⊆ D → BrightWindow d L hi η M C c D := by
  obtain ⟨N,x,ν,y,l⟩ := bright_lower r₀ p j
  obtain ⟨A,z,C,g,u⟩ := bright_upper r₀ p j
  have b₁ : 0 < pressureUnit * SI.light^3 := by norm_num [pressureUnit,Fusion.keV,SI.light]
  let B := pressureUnit * SI.light^3 * (max N A)^2 / 8
  have result (D : Set Space) (m : MeasurableSet D) (c : ℝ) (o : 0 < c)
      (f : Precise d D ν c) :
      BrightWindow d L hi η B C (min 1 c) D := by
    intro α h K r e n H k
    have w : max N A ≤ amplitude r D e := by
      change pressureUnit * SI.light^3 * (max N A)^2 / 8 ≤
        pressureUnit * SI.light^3 * (amplitude r D e)^2 / 8 at k
      exact le_of_sq_le_sq
        (le_of_mul_le_mul_left ((div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 8)).mp k) b₁)
        (norm_nonneg _)
    refine ⟨l α h r D m e n ((le_max_left ..).trans w) _ ⟨lt_min one_pos o,min_le_left ..⟩ ?_,
      u α h r D m e n ((le_max_right ..).trans w)⟩
    exact fun i a s q => f i a s (Ioc_subset_Ioc_right (min_le_right ..) q)
  refine ⟨B,div_pos (mul_pos b₁ (pow_pos (lt_max_of_lt_left x) _)) (by norm_num),C,g,?_,?_⟩
  · intro D m
    obtain ⟨c,o,f⟩ := precise_fixed D d y
    exact ⟨min 1 c,⟨lt_min one_pos o,min_le_left ..⟩,result D m c o f⟩
  intro δ q
  obtain ⟨c,o,f⟩ := precise_common d y q
  exact ⟨min 1 c,⟨lt_min one_pos o,min_le_left ..⟩,fun D m a => result D m c o (f D m a)⟩

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
