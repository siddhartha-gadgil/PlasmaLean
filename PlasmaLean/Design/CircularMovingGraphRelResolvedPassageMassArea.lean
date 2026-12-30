/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageMassLower

/-! # From transverse population to an area-order lower bound for an observed flow -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage


variable {j : PulseSpecies}

theorem Band.area (k : Band x j n) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : Gross.region A (SI.light*Λ) ⊆ protectedSI v W w Λ)
    (g : Gross.region A (SI.light*Λ) ⊆ D)
    {f : Space → ℝ} (mf : Measurable f)
    {c₁ c₂ : ℝ} (p : 0 ≤ c₁)
    (weight : ENNReal.ofReal c₂ ≤ ∫⁻ z in A, ENNReal.ofReal (f z))
    {G : Gross.Tree.Kinetic.State → ℝ}
    (ig : Integrable G (occupied D r.system (position j) 0 10))
    (ng : 0 ≤ᵐ[occupied D r.system (position j) 0 10] G)
    (lo : ∀ᵐ s ∂occupied D r.system (position j) 0 10,
      s.2.1 ∈ Gross.region A (SI.light*Λ) → s.2.2 ∈ ball k.centre k.radius →
      c₁ / (SI.light*Λ) * f ((SI.light*Λ)⁻¹ • s.2.1) ≤ G s) :
    c₁ * k.κ * c₂ * (SI.light*Λ)^2 ≤
      ∫ s, G s ∂occupied D r.system (position j) 0 10 := by
  let l := SI.light*Λ
  have pl : 0 < l := mul_pos light_pos d.length
  have a : 0 ≤ c₁ / l := div_nonneg p pl.le
  have d₀ : 0 ≤ k.κ * l^3 := mul_nonneg k.positive.le (pow_nonneg pl.le _)
  have e : c₁ * k.κ * c₂ * (SI.light*Λ)^2 = c₁/l * (k.κ*l^3*c₂) := by
    change c₁ * k.κ * c₂ * l^2 = _
    field_simp
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae ng),
    ofReal_integral_eq_lintegral_ofReal ig ng,e,ENNReal.ofReal_mul a,
    ENNReal.ofReal_mul d₀]
  have b := k.lower r h reg m q g _ mf.ennreal_ofReal
  refine (mul_le_mul_right ((mul_le_mul_right weight _).trans b) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [lo] with s i
  unfold test
  split
  · next z =>
      rw [← ENNReal.ofReal_mul a]
      exact ENNReal.ofReal_le_ofReal (i z.1 z.2)
  simp

end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
