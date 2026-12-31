/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastInventoryForecast

/-! # One pulse with the weighted reserve and a common inverse-square threshold -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

namespace Fast.Charged
variable {u₀ u₁ : Cell} {G : Cell → ℝ} {C : ℝ≥0}
    {j k f : Species.Phase → ℝ} {Y : ℝ → RelJump.Square}
    {A D E U : Set Space} {t H : ℝ}


/-- The reference-volume criterion credits reactions in the inner part of
the preparation collar. All detector gaps and comparison bounds use one
physical pulse for each permitted choice of scattering strengths. -/
theorem quantitative_weighted (b : Family J x (Spatial.chargeUnit ε) M 10) (cover : Covers b y)
    (pw : 0 < w) :
    ∃ L₀ > b.Q + 2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
    Bornology.IsBounded W → MeasurableSet W → Surplus d y → WeightedReserve d →
    ∀ δ > (0 : ℝ), ∀ l ≥ (1 : ℝ), 240 * WallBirth.bound b.P ≤ l →
    ∃ Y, Isotropic d L hi Y ∧
    ∃ K ≥ (0 : ℝ), ∃ H > (0 : ℝ), ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D > (0 : ℝ),
    ∃ E > (0 : ℝ), ∃ P > (0 : ℝ), ∃ Z > (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) 1, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
    ∃ r : Physical d L hi α K, Funded r ∧ Gaussian r δ l η ∧
      Predicted r Y η B C D ∧ Wave.Release.MeasuredRate r (E * η) ∧
      PowerForecast r Y η P Z := by
  obtain ⟨L₀,o,h⟩ := fixed_charged b pw
  refine ⟨L₀,o,?_⟩
  intro L z F f hi Λ W S d bw mw p q δ n l a m
  obtain ⟨g,r,_⟩ := h L z F f hi d
  obtain ⟨Y,j⟩ := g.limit
  obtain ⟨K,k,U,i,u⟩ := gaussian g n a m
  obtain ⟨V,x₀,v⟩ := r.weighted_paid g cover f bw mw p q
  obtain ⟨T,_,B,hb,C,hc,D,hd,t⟩ := r.predict g f j
  obtain ⟨R,_,E,he,y⟩ := Wave.Release.measured_rate g r
  obtain ⟨G,_,P,hp,Z,hz,w₁⟩ := r.power_forecast g f j
  let H := max (max U V) (max T (max R G))
  refine ⟨Y,j,K,k,H,i.trans_le ((le_max_left ..).trans (le_max_left ..)),
    B,hb,C,hc,D,hd,E,he,P,hp,Z,hz,?_⟩
  intro η e α w hα
  have d₀ {a : ℝ} (h : a ≤ H) (i : Fin 6) (m : i ≠ 5) : a / η ^ 2 ≤ α i :=
    (div_le_div_of_nonneg_right h (sq_nonneg _)).trans (hα i m)
  obtain ⟨r₀,s⟩ := u η e α w (d₀ ((le_max_left ..).trans (le_max_left ..)))
  exact ⟨r₀,v α w (fun i b => (steady_threshold x₀.le
      ((le_max_right ..).trans (le_max_left ..)) e).trans (hα i b)) r₀,s,
    t η e α w (d₀ ((le_max_left ..).trans (le_max_right ..))) r₀,
    y η e α w (d₀ ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))) r₀,
    w₁ η e α w (d₀ ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))) r₀⟩


end Fast.Charged
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
