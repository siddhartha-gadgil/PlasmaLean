/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureCovered

/-! # Raw activated collision observables against the radial inventories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)
variable {t : ℝ}


include g in
theorem Radials.observable (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ B) (ht : t ∈ Icc 0 10)
    {Φ : Space × Space → ℝ} (o : Observable b₀.P Φ A) :
    ReadGap (fun z => rawGate v.a.p (U t z)*rawScore b₀.P Φ (U t z))
      (fun z => rawGate v.a.p (sharpCells x y Λ t z)*rawScore b₀.P Φ (sharpCells x y Λ t z))
      ((Stability.cost (gate b₀ hi) v.a.p b₀.P A : ℝ)*B) := by
  have f := Stability.reading_lip o (gate b₀ hi) v.a.p
  have m := h.lip d.length ht (readable d.profile d.evolution tr t) f (by
    rw [Stability.reading_eq (vacuum_covered g),gate_zero,zero_mul])
  simp only [fun z => Stability.reading_eq (g.covered d tr t z) v.a.p Φ,
    fun z => Stability.reading_eq (g.sharp_covered ht Λ z) v.a.p Φ] at m
  exact m

def eventPrice (b : Family J x e M 10) (hi : Rel.Collision.A+7000 ≤ F) :=
  (Stability.cost (gate b hi) v.a.p b.P 1 : ℝ)

theorem eventPrice_nonneg (b : Family J x e M 10) (hi : Rel.Collision.A+7000 ≤ F) :
    0 ≤ eventPrice b hi := NNReal.coe_nonneg _

include g in
theorem Radials.events (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ B) (ht : t ∈ Icc 0 10) :
    ReadGap (fun z => Operation.events v.a.p b₀.P (U t z))
      (fun z => Operation.events v.a.p b₀.P (sharpCells x y Λ t z)) (eventPrice b₀ hi*B) :=
  g.observable d tr h ht (observable_one _)

theorem events_zero (b : Calibrated) (P : Parameters) : Operation.events b P 0 = 0 := by
  rw [Operation.events,gate_zero,zero_mul]

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
