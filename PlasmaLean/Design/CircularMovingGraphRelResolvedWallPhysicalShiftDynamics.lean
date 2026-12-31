/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftEstimate

/-! # Uniform second moment on the gain pulse -/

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

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open Fast Fast.Charged

/-- The variance, internal first-contact bounds and heat and gain readings
use the same preparation, solution, and path laws. -/
theorem quantitative_variance (b : Family J x (Spatial.chargeUnit ε) M 10) (cover : Covers b y)
    (pw : 0 < w) :
    ∃ L₀ > b.Q + 2, ∀ L ≥ L₀, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
    ∀ {Λ : ℝ} {W : Set Space} {S : ℝ → Ray.MatrixField} (d : Loaded b W S w Λ),
    Bornology.IsBounded W → MeasurableSet W → Surplus d y → WeightedReserve d →
    ∀ δ > (0 : ℝ), ∀ l ≥ (4 : ℝ), 240 * WallBirth.bound b.P ≤ l →
    ∃ Y, Isotropic d L hi Y ∧
    ∃ K ≥ (0 : ℝ), ∃ H > (0 : ℝ), ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ D > (0 : ℝ),
    ∃ E > (0 : ℝ), ∃ P > (0 : ℝ), ∃ Z > (0 : ℝ), ∃ V > (0 : ℝ),
    ∀ η ∈ Ioc (0 : ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
    (∀ i, i ≠ 5 → H / η ^ 2 ≤ α i) →
    ∃ r : Physical d L hi α K, Funded r ∧ Gaussian r δ l η ∧
      Predicted r Y η B C D ∧ Wave.Release.MeasuredRate r (E * η) ∧
      PowerForecast r Y η P Z ∧ Survey r δ l η ∧
      Diffusive r Y (domain b.R Λ) (V * η) := by
  obtain ⟨L₀,o,h⟩ := quantitative_transport b cover pw
  obtain ⟨L₁,_,j⟩ := fixed_charged b pw
  refine ⟨max L₀ L₁,o.trans_le (le_max_left ..),?_⟩
  intro L z F f hi Λ W S d bw mw p q δ n l a m
  obtain ⟨Y,y,K,k,H,w,B,hb,C,hc,D,hd,E,he,P,hp,Z,hz,t⟩ :=
    h L ((le_max_left ..).trans z) F f hi d bw mw p q δ n l a m
  obtain ⟨g,r,_⟩ := j L ((le_max_right ..).trans z) F f hi d
  obtain ⟨T,_,V,v,u⟩ := diffusion_rate r g y (regular b.R Λ) k
  refine ⟨Y,y,K,k,max H T,lt_max_of_lt_left w,B,hb,C,hc,D,hd,E,he,P,hp,Z,hz,V,v,?_⟩
  intro η e α n hα
  obtain ⟨r,v₀,v₁,v₂,v₃,v₄,v₅⟩ := t η e α n
    (fun i b => (div_le_div_of_nonneg_right (le_max_left ..) (sq_nonneg η)).trans (hα i b))
  exact ⟨r,v₀,v₁,v₂,v₃,v₄,v₅,u η e α n (fun i b =>
    (div_le_div_of_nonneg_right (le_max_right ..) (sq_nonneg η)).trans (hα i b)) r⟩

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
