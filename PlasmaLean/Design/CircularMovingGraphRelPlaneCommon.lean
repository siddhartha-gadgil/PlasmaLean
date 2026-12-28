/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowFamily
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarWeakDevice

/-! # Weak meridional response and sharp charge transfer on a common pulse -/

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

open Conduction


namespace Conduction.PlanarResponse.Opening


/-- The corrected volume probe and the sharp plane have different
normalizations and different spatial tests. These conclusions use the
same run for every nonzero winding and every offset in the band. -/
def CommonReadings {τ b : ℝ} (d : Device τ b) (ε η : ℝ) : Prop :=
  Nonempty (MeridionalForm d) ∧ (∃ i, d.amps i ≠ 0) ∧
  ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9),
    ∃ (par : Parameters) (P₀ R₀ N Q : ℝ) (d₀ : 0 ≤ par.A + 10*N),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
        ∀ a : MeridionalForm d, ∀ δ > (0:ℝ),
          ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
            ∃ r : MeteredRun d.v d.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
              (fun i s => α i/s^3) d.W C Λ, r.Canonical ∧
              (∀ z ∈ Ioo (-SI.light) SI.light, SharpReading r z (η * |linkedSI d ε Λ|)) ∧
              ∀ i, d.amps i ≠ 0 → WeakSignal r a i δ T

theorem common_readings {τ b h ρ U ε η w : ℝ} {d : Device τ b} (he : 0 < ε)
    (m : ∀ᶠ Λ in atTop, d.MeasuredAt h ρ U ε η w Λ) : CommonReadings d ε η := by
  refine ⟨meridional_form d,d.winding_nonzero,?_⟩
  intro c x y
  obtain ⟨_,_,_,par,P₀,R₀,N,Q,d₀,k⟩ := device_weak_meridian d x y he
  refine ⟨par,P₀,R₀,N,Q,d₀,?_⟩
  intro α pos
  filter_upwards [k α pos] with L t
  obtain ⟨C,f⟩ := t
  refine ⟨C,?_⟩
  intro F fl hi a δ pd
  obtain ⟨available,get⟩ := f F fl hi
  filter_upwards [get a δ pd] with T atT
  obtain ⟨d₁,h₁,ok⟩ := atT
  filter_upwards [available,m,ok] with Λ hit p bound
  obtain ⟨_,r,canonical⟩ := hit
  have sg := (SheetRun.cube_rates pos rfl L).2.2
  exact ⟨r,canonical,(p.sharp sg r).2,bound 0 (by simpa using h₁.le) C r⟩

end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
