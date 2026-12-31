/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChargedMoment

/-! # Continuous energy and number readings of the two-body source -/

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

open Rel.Kernel.Local

def powerTest (a : Calibrated) (P : Parameters) (g : Species.Momentum → ℝ) (U : Cell) :=
  ∫ p, fusion a P U p * g p ∂Species.μ

namespace Charged

variable {A : Calibrated} {P : Parameters} {g : Species.Momentum → ℝ}
    {U V : Cell}

theorem fusion_ae (A : Calibrated) (u : Ceiling fuels P.A U) :
    fusion A P U =ᵐ[Species.μ] fun p => rawGate A U * Reaction.net P U p := by
  filter_upwards [(physical_fuels P u le_rfl).net] with p k
  rw [fusion,k]

theorem power_integrable (A : Calibrated) (u : Ceiling fuels P.A U)
    (c : Continuous g) : Integrable (fun p => fusion A P U p * g p) Species.μ := by
  have j := Reaction.net_integrable P U (φ:=fun i x => g (i,x))
    (fun i => c.comp (continuous_const.prodMk continuous_id))
  apply (j.const_mul (rawGate A U)).congr
  filter_upwards [fusion_ae A u] with p k
  rw [k,mul_assoc]

theorem band (P : Parameters) :
    ∃ S : Set Species.Momentum, IsCompact S ∧ ∀ {u : Cell}, Ceiling fuels P.A u →
      ∀ A : Calibrated, ∀ᵐ p ∂Species.μ, p ∉ S → fusion A P u p = 0 := by
  obtain ⟨R,z⟩ := Reaction.net_reach (p:=1) P
  refine ⟨univ ×ˢ closedBall (0:Space) R,
    isCompact_univ.prod (isCompact_closedBall ..),?_⟩
  intro u h A
  filter_upwards [fusion_ae A h,z R le_rfl u] with p m k a
  rw [m,k (fun w => a ⟨mem_univ _,w⟩),mul_zero]

theorem power_detector (P : Parameters) (c : Continuous g) :
    ∃ w, MemLp w 2 Species.μ ∧ ∀ {U V : Cell}, Ceiling fuels P.A U → Ceiling fuels P.A V →
      ∀ A : Calibrated, ∀ f : Species.Momentum → ℝ,
      (∀ᵐ y ∂Species.μ, f y = fusion A P U y - fusion A P V y) →
        (∫ y, f y * w y ∂Species.μ) = powerTest A P g U - powerTest A P g V := by
  obtain ⟨S,m,n⟩ := band P
  refine ⟨S.indicator g,?_,?_⟩
  · obtain ⟨C,q⟩ := m.exists_bound_of_continuousOn c.continuousOn
    refine (memLp_indicator_const (μ:=Species.μ) 2 m.measurableSet.nullMeasurableSet C
      (.inr m.measure_lt_top.ne)).mono' (c.measurable.indicator m.measurableSet).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases e : x ∈ S
    · rw [indicator_of_mem e,indicator_of_mem e]; exact q _ e
    rw [indicator_of_notMem e,indicator_of_notMem e,norm_zero]
  intro U V u v A f d
  rw [powerTest,powerTest,← integral_sub (power_integrable A u c) (power_integrable A v c)]
  apply integral_congr_ae
  filter_upwards [d,n u A,n v A] with y h i j
  rw [h,← sub_mul]
  by_cases b : y ∈ S
  · rw [indicator_of_mem b]
  rw [i b,j b,sub_zero,zero_mul,zero_mul]

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
