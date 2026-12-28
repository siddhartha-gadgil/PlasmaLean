/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbScale

/-! # One physical scale for a finite choice of kinetic operating conditions -/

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

/-- Pick the pair of reaction laws at every setting first. Any finite
list of settings and scattering coefficients then works on every
sufficiently large common dilation at a common positive tolerance.
The base winding, physical permittivity and hence the physical winding
currents are shared. The sensors and the observer may vary with the
setting. -/
def Scenarios : Prop :=
  let I := Icc (52000:ℝ) 52002
  ∃ x : ∀ c : I, Zone d.a c.val 1, ∃ y : ∀ c : I, Zone d.a c.val 0.9,
    (∀ c, Homogeneous (x c) ∧ Homogeneous (y c) ∧
      Reacting (x c) (y c) pulsePermeability d.v d.H) ∧
    ∀ ε : ℝ, 0 < ε →
    (∀ c, LaunchJumps (x c) (y c) ε d.v d.H ∧
      d.RobustOperation (x c) (y c) ε d.markedCuts) ∧
    ∀ (ι : Type) [Finite ι] (w : ι → I) (α : ι → Fin 6 → ℝ), (∀ i j, 0 ≤ α i j) →
      ∀ e m z f : ℝ, 0 < e → 0 < m → 0 < z → 0 < f →
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ Λ : ℝ in atTop,
        ∀ i, d.ReadyFor (x (w i)) (y (w i)) ε (α i) e m z f δ Λ

theorem scenarios (burn : d.RobustBurn) : d.Scenarios := by
  let I := Icc (52000:ℝ) 52002
  choose x y k using fun c : I => d.zones c.val c.property
  refine ⟨x,y,fun c => ⟨(k c).1,(k c).2,(d.trials (x c) (y c)).1⟩,?_⟩
  intro ε he
  have op (c : I) := d.robust_operation burn he (show d.Survey (x c) (y c) d.markedCuts
    from d.anchored_plans (x c) (y c))
  refine ⟨fun c => ⟨((d.trials (x c) (y c)).2.2 ε he).1,op c⟩,?_⟩
  intro ι _ w α pos e m z f pe pm pz pf
  have h (i : ι) := d.ready_for (op (w i)) (pos i) pe pm pz pf
  filter_upwards [eventually_all.mpr h] with δ hδ
  exact eventually_all.mpr hδ

end Device

/-- The ten-second theorem with a common physical size for any finite
list of settings and all allowed perturbations at each setting. -/
theorem ten_second_scenarios (τ b : ℝ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ d : Device τ b, d.TenSeconds ∧ d.RobustBurn ∧ d.Scenarios := by
  obtain ⟨d,h,g⟩ := ten_second_robust τ b pt pb
  exact ⟨d,h,g,d.scenarios g⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
