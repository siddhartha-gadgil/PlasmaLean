/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpSignals

/-! # A single preparation for prescribed cuts and all launch probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.PlanarResponse.Opening

open Rel.Kernel Spatial


open MeteredRun

variable {τ β c ε P₀ R₀ N Q D L C Λ tol ρ γ η width U h B : ℝ} {κ : ℝ≥0}
    {w : Device τ β} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F}
    {α : Fin 6 → ℝ}

/-- Every run with a fixed sufficiently accurate preparation obeys the
sharp budgets simultaneously for all prescribed offsets. The perturbation
and dilation thresholds are uniform in every observation parameter. -/
def Protected (w : Device τ β) (ε width η γ : ℝ) : Prop :=
  ∀ {c : ℝ} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {par : Parameters} {P₀ R₀ N Q D L : ℝ} {d₀ : 0 ≤ par.A + 10*N}
    {F : ℝ} {hi : Rel.Collision.A + 7000 ≤ F} {α : Fin 6 → ℝ},
    Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α →
    ∃ d > (0:ℝ), ∀ᶠ Λ : ℝ in atTop, ∀ tol, |tol| ≤ d → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i / s^3) w.W C Λ tol, Readings r width η γ

/-- The same measurement claims coexist with every fixed choice of the
launch probes. For the lower bounds the thresholds may depend on the
probe and on the chosen early observation time. The metered class contains
an actual canonical release obeying all the claims. -/
def Prescribed (w : Device τ β) (ε width η γ : ℝ) : Prop :=
  Nonempty (MeridionalForm w) ∧ Nonempty (BodyMask w) ∧
  (∀ ρ > (0:ℝ), Nonempty (SectorProfile ρ)) ∧ (∃ i, w.amps i ≠ 0) ∧
  ∀ {c : ℝ} (x : Zone w.a c 1) (y : Zone w.a c 0.9),
    ∃ (par : Parameters) (P₀ R₀ N Q D : ℝ) (d₀ : 0 ≤ par.A + 10*N),
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
        Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α ∧
        ∀ (m : BodyMask w) {σ : ℝ} (p : SectorProfile σ) (θ : ℝ) (a : MeridionalForm w),
        ∀ δ > (0:ℝ), ∀ᶠ T in 𝓝[>] (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
          0 < Λ ∧
          (∃ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
            (fun i s => α i / s^3) w.W C Λ,
              r.Canonical ∧ Readings r width η γ ∧ Signals r m p θ a δ T) ∧
          ∀ tol, |tol| ≤ d → ∀ C',
            ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
              (fun i s => α i / s^3) w.W C' Λ tol, Readings r width η γ ∧ Signals r m p θ a δ T

theorem Protected.prescribed (q : Protected w ε width η γ) (he : 0 < ε) :
    Prescribed w ε width η γ := by
  refine ⟨meridional_form w,body_mask w,fun _ h => sector_profile h,w.winding_nonzero,?_⟩
  intro c x y
  obtain ⟨par,P₀,R₀,N,Q,D,d₀,h⟩ := preparation w x y he
  refine ⟨par,P₀,R₀,N,Q,D,d₀,?_⟩
  intro α pos
  filter_upwards [h α pos] with L hl
  obtain ⟨C,_,_,_,k⟩ := hl
  refine ⟨C,?_⟩
  intro F fl hi
  obtain ⟨ready,available⟩ := k F fl hi
  obtain ⟨d₁,p₁,upper⟩ := q ready
  refine ⟨ready,?_⟩
  intro m σ p θ a δ pd
  filter_upwards [ready.signals m p θ a pd] with T good
  obtain ⟨d₂,p₂,lower⟩ := good
  refine ⟨_,lt_min p₁ p₂,?_⟩
  filter_upwards [available,upper,lower] with Λ z hiL loL
  obtain ⟨p,_,⟨u⟩,_⟩ := z.1
  obtain ⟨r,b,_⟩ := z.2 u
  exact ⟨p,⟨r,b,hiL 0 (by simpa using p₁.le) C r,loL 0 (by simpa using p₂.le) C r⟩,
    fun tol b C' r => ⟨hiL tol (le_min_iff.mp b).1 C' r,loL tol (le_min_iff.mp b).2 C' r⟩⟩

theorem GlobalSlabs.protected (g : GlobalSlabs κ ρ B) (sh : PolarShape κ ρ w.v w.H)
    (pr : 0 < ρ) (pg : 0 < γ) (a : Sections.chargeThreshold ρ ε γ B < w.l)
    (m : ∀ᶠ Λ in atTop, w.MeasuredAt h ρ U ε η width Λ)
    (law : ∀ᶠ Λ in atTop, Sections.Currents w κ ρ ε Λ) : Protected w ε width η γ := by
  intro c x y par P₀ R₀ N Q D L d₀ F hi α ready
  exact g.readings sh pr pg a m law ready

end Conduction.PlanarResponse.Opening
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
