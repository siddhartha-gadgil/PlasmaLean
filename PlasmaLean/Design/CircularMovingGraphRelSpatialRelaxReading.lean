/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxProfile

/-! # The same detector reads plane flux and displacement on the kinetic pulse -/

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
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)


open Conduction

/-- The current is in amperes. The coefficient ξ multiplies the
normalized length parameter. -/
structure Reading (h ξ : ℝ) (f : ℝ → ℝ) : Prop where
  ready : Conduction.Ready d.v d.W h Λ
  unit : (∫ y, weighted (SI.light*Λ) f y) = 1
  positive : ∀ y, 0 ≤ weighted (SI.light*Λ) f y
  integral : ∀ t ∈ Icc (0:ℝ) 10, currentSI r (cut f) t =
    ∫ y, weighted (SI.light*Λ) f y * Conduction.amperes r t y
  physical : ∀ t ∈ Icc (0:ℝ) 10, |currentSI r (cut f) t| < ξ * Λ
  balance : ∀ t ∈ Icc (0:ℝ) 10, ∀ u ∈ Icc (0:ℝ) 10,
    (∫ s in t..u, currentSI r (cut f) s) = flux r (cut f) t - flux r (cut f) u
  rate : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
    HasDerivAt (flux r (cut f)) (-currentSI r (cut f) t) t

theorem read {h ξ : ℝ} {f : ℝ → ℝ} (a : Detector h f) (he : 0 < ε)
    (k : Conduction.Ready d.v d.W h Λ)
    (b : ∀ t ∈ Icc (0:ℝ) 10, |currentSI r (cut f) t| < ξ * Λ) :
    Reading r h ξ f := by
  have p := mul_pos light_pos k.1
  exact ⟨k,(weighted_mass p f).trans a.mass,
    fun _ => mul_nonneg (inv_pos.mpr p).le (a.pos _),
    fun _ ht => current_sections r he k.1 a.profile ht,b,
    fun _ ht _ hu => meridian_balance r d.wall he k a.profile ht hu,
    meridian_displacement r d.wall he k a.profile⟩

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
