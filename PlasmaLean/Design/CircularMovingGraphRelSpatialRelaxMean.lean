/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxSharp

/-! # Measured interval averages with no smoothing at either endpoint -/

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

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}

variable {τ b₀ c ε : ℝ} {d : Device τ b₀}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)


/-- The denominator is the physical width. The two endpoints use
reference coordinates. -/
def mean (a b t : ℝ) :=
  (∫ y in Ioo (SI.light*Λ*a) (SI.light*Λ*b), Conduction.amperes r t y) /
    (SI.light*Λ*(b-a))

theorem mean_eq (he : 0 < ε) (pl : 0 < Λ) (ht : t ∈ Icc (0:ℝ) 10) (a b : ℝ) :
    mean r a b t = currentSI r (cut (sharp a b)) t / (b-a) := by
  rw [mean,sharp_eq r he pl ht]
  simp only [div_eq_mul_inv,mul_inv,mul_assoc]

theorem central (ph : 0 < h) (pl : 0 < Λ) (t : ℝ) :
    mean r (-h) h t = signedMean r h t := by
  rw [mean,signedMean,band_length (mul_pos light_pos pl) ph,Conduction.band,
    mul_neg,sub_neg_eq_add,← two_mul]
  congr 1
  ring

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
