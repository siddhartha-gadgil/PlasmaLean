/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDeviceExperiment
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAnchoredPlans
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleasePhase

/-! # Simultaneous existence at large physical scales for a ten-second kinetic release -/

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

variable {τ b c ε : ℝ} (d : Device τ b)

/-- The first two anchors are the images of the marked core cells. Their
normalized volume labels precede the two pressure interfaces. -/
def markedCuts (Λ : ℝ) (E : Set Space) (U : ℝ → Set Space) : Prop :=
  let D := SI.light*Λ
  Anchors ((fun z : Space => D • z) '' core d.pair.R d.pair.z)
    ((fun z : Space => D • z) '' core d.pair.S d.pair.w)
    (Dilation.back D ⁻¹' core d.v.R d.v.z) E U

/-- The conducting wall is fixed for the ideal stability test. The kinetic
pulse starts with the balanced field and the pressure tensors of the two
zones. Release allows a disturbance near their interfaces. -/
def TenSeconds : Prop :=
  d.Ideal ∧ ∀ c ∈ Icc (52000:ℝ) 52002,
    ∃ x : Zone d.a c 1, ∃ y : Zone d.a c 0.9, Homogeneous x ∧ Homogeneous y ∧
      Reacting x y pulsePermeability d.v d.H ∧
      ∀ ε : ℝ, 0 < ε → LaunchJumps x y ε d.v d.H ∧ d.Operating x y ε d.markedCuts ∧
      ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → ∀ draw : ℝ≥0, ∀ minD e m z f : ℝ,
        0 < e → 0 < m → 0 < z → 0 < f →
          d.Experiment x y ε d.markedCuts α draw minD e m z f

theorem ten_seconds : d.TenSeconds := by
  refine ⟨d.ideal,?_⟩
  intro c hc
  obtain ⟨x,y,hx,hy⟩ := d.zones c hc
  obtain ⟨r,_,q⟩ := d.trials x y
  refine ⟨x,y,hx,hy,r,?_⟩
  intro ε he
  have h := d.operating he (show d.Survey x y d.markedCuts from d.anchored_plans x y)
  exact ⟨(q ε he).1,h,fun _ ha draw minD _ _ _ _ pe pm pz pf =>
    d.experiment h ha draw minD pe pm pz pf⟩

end Device

/-- A single reference geometry and nonzero winding, with kinetic
measurements on the actual marked cells and all intermediate cuts.
The wall and heat readings use the causal, insulated, local storage model.
The scale is not bounded above and no claim of net electric output is made. -/
theorem ten_second_device (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds := by
  obtain ⟨d⟩ := device_exists τ b pt pb
  exact ⟨d,d.ten_seconds⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
