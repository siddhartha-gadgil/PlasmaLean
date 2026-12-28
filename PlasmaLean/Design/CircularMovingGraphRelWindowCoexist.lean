/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowFamily

/-! # Small closed currents and an early nonzero response in the same run -/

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

/-- Actual runs satisfying both bounds. The normalized pressure-face
probe is localized. The upper bounds are on a closed angular form and
on the fixed forward meridian strip. They do not imply vanishing local motion. -/
def Coexist {τ b : ℝ} (d : Device τ b) (h ρ ε η w : ℝ) : Prop :=
  ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9),
    (∃ i, d.amps i ≠ 0) ∧
    ∃ (par : Parameters) (P₀ R₀ N Q : ℝ) (d₀ : 0 ≤ par.A + 10*N),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, ∀ F ≥ L, ∀ hi : Rel.Collision.A+7000 ≤ F,
        ∀ i, d.amps i ≠ 0 → ∀ φ : ℝ, 0 < relativeLower d x ε i φ ∧
          ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∃ a ∈ band (min h ρ / 2) Λ, a = 0 ∧
            ∃ r : MeteredRun d.v d.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
              (fun j s => α j/s^3) d.W C Λ, r.Canonical ∧
              Response r turn (η * |linkedSI d ε Λ|) ∧
              (∀ u ∈ Icc w (SI.light*20), Detector r a u (η * |linkedSI d ε Λ|)) ∧
              relativeLower d x ε i φ * T^3 < |∫ t in Ioc 0 T, relativeProbe r i φ t|

theorem coexist {τ b h ρ U ε η w : ℝ} {d : Device τ b} (he : 0 < ε)
    (m : ∀ᶠ Λ in atTop, d.MeasuredAt h ρ U ε η w Λ) : Coexist d h ρ ε η w := by
  intro c x y
  obtain ⟨i,p,p₀,R,N,Q,d₀,k⟩ := device_nonzero d x y he
  refine ⟨i,p,p₀,R,N,Q,d₀,?_⟩
  intro α pos
  filter_upwards [k α pos] with L t
  obtain ⟨C,f⟩ := t
  refine ⟨C,?_⟩
  intro F fl hi i pi φ
  obtain ⟨avail,get⟩ := f F fl hi
  obtain ⟨pl,now⟩ := get i pi φ
  refine ⟨pl,?_⟩
  filter_upwards [now] with T atT
  obtain ⟨δ,pδ,b⟩ := atT
  filter_upwards [avail,m,b] with Λ hit a low
  obtain ⟨_,r,canonical⟩ := hit
  obtain ⟨s,⟨left,right⟩,_⟩ := a.instrument
  have z : 0 ∈ band (min h ρ / 2) Λ := ⟨by linarith,by linarith⟩
  have sg := (SheetRun.cube_rates pos rfl L).2.2
  exact ⟨0,z,rfl,r,canonical,(a.angular sg r).1,fun w hw => ((a.centered w hw).2 sg r).1,
    low 0 (by simpa using pδ.le) C r⟩

end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
