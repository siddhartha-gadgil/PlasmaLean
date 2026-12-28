/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundReady

/-! # Simultaneous chart bounds and a continuum of observed cuts -/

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


namespace Device
variable {τ b : ℝ} (d : Device τ b)

/-- Fix the chart area to volume limit K, the lower reference radius a,
and the transport and operational tolerances in advance. All finite lists
of settings admit a common size and perturbation radius. For each setting
the spherical band from a to w₀ is part of the measured plan. -/
def RoundScenarios : Prop :=
  let I := Icc (52000:ℝ) 52002
  ∃ (q : Space) (w₀ : ℝ), d.Fits q w₀ ∧
  ∃ x : ∀ c : I, Zone d.a c.val 1, ∃ y : ∀ c : I, Zone d.a c.val 0.9,
    (∀ c, Homogeneous (x c) ∧ Homogeneous (y c) ∧
      Reacting (x c) (y c) pulsePermeability d.v d.H) ∧
    ∀ ε : ℝ, 0 < ε →
    (∀ c, LaunchJumps (x c) (y c) ε d.v d.H ∧
      d.RobustOperation (x c) (y c) ε (d.RoundMarkers q w₀)) ∧
    ∀ (ι : Type) [Finite ι] (w : ι → I) (α : ι → Fin 6 → ℝ), (∀ i j, 0 ≤ α i j) →
      ∀ (K : ℝ) (a : ℝ), a ∈ Ioc (0:ℝ) w₀ →
      ∀ e m z f frac joules : ℝ, 0 < e → 0 < m → 0 < z → 0 < f → 0 < frac → 0 < joules →
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ Λ : ℝ in atTop,
        ∀ i, d.ExitSize frac Λ ∧ d.GrossSize (x (w i)) frac joules Λ ∧
          Gross.Uniform (x (w i)) K (SI.light*Λ) frac joules ∧
          Gross.Uniform (x (w i)) (Gross.roundBound a) (SI.light*Λ) frac joules ∧
          d.RoundReadyFor q w₀ (x (w i)) (y (w i)) ε (α i) e m z f frac joules δ Λ


theorem round_scenarios (burn : d.RobustBurn) : d.RoundScenarios := by
  obtain ⟨q,w₀,fit⟩ := d.fits
  obtain ⟨x,y,k,h⟩ := d.scenarios burn
  refine ⟨q,w₀,fit,x,y,k,?_⟩
  intro ε he
  have op (c) := d.round_operation burn (x c) (y c) he fit
  refine ⟨fun c => ⟨((h ε he).1 c).1,op c⟩,?_⟩
  intro ι _ w α pos K a _ e m z f frac joules pe pm pz pf pn pj
  have t (i : ι) := d.round_ready_for (op (w i)) (pos i) pe pm pz pf pn pj
  have g (i : ι) := d.gross_size (x (w i)) pn pj
  have j (i : ι) := Gross.uniform (x (w i)) K pn pj
  have l (i : ι) := Gross.uniform (x (w i)) (Gross.roundBound a) pn pj
  filter_upwards [eventually_all.mpr t] with δ trial
  filter_upwards [d.exit_size pn,eventually_all.mpr g,eventually_all.mpr j,
    eventually_all.mpr l,eventually_all.mpr trial] with Λ size gross charts rounds live i
  exact ⟨size,gross i,charts i,rounds i,live i⟩

end Device

theorem ten_second_round_scenarios (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ d.RobustBurn ∧ d.ExitScenarios ∧ d.RoundScenarios := by
  obtain ⟨d,h,g,_,_,_,a⟩ := ten_second_exit_envelope τ b pt pb
  exact ⟨d,h,g,a,d.round_scenarios g⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
