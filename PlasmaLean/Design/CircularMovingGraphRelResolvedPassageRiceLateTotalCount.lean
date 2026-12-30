/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateMiddle
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceThermal

/-! # Per-orientation Rice normalization for the four thermal labels -/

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

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Encounter
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
    {t Δ : ℝ}

variable {Q : Fin 4 → Measure Kinetic.Book} {r : Measurement d}

theorem Law.total_count (h : Law r A X Q) (i : Fin 4) (s : |σ| = 1) :
    Integrable (fun z => ((times A σ z).card : ℝ)) (Q i) ∧
    (∫ z, ((times A σ z).card : ℝ) ∂Q i) = r.transfer X i (fun _ => 1) σ I := by
  have g := h.transfer i s (continuous_const (y:=(1:ℝ)))
    (by simpa only [abs_one] using
      h.sampled.radial i σ σ s s (fun _ => 1) continuous_const (fun _ _ => rfl))
  have e : sum A σ (fun _ => (1:ℝ)) = fun z => ((times A σ z).card : ℝ) := by
    ext z
    simp [sum]
  rw [e] at g
  exact g

theorem Law.mark_count (h : Law r A ((SI.light*Λ) • Forms.torusMap R Z) Q)
    (c : d.Preserved y r.cells) (e : EmbeddedTorus R Z)
    (f : Set.range (Forms.torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (i : Fin 4) (s : |σ| = 1) :
    Integrable (fun z => ((times A σ z).card : ℝ)) (Q i) ∧
      (∫ z, ((times A σ z).card : ℝ) ∂Q i) =
        (SI.light*Λ)^2 * unitFlux x (Forms.torusMap R Z) i := by
  have m : Set.range ((SI.light*Λ) • Forms.torusMap R Z) ⊆ protectedSI v W w Λ := by
    rw [torusMap_dilate] at f
    rintro _ ⟨w,rfl⟩
    exact physical_point (f (mem_range_self w))
  have b := h.total_count i s
  rw [r.transfer_half c m (contDiff_const.smul e.toPeriodicC2Torus.contDiff_torusMap)
    s measurableSet_Icc Subset.rfl _ continuous_const (fun _ => rfl),
    Gross.amount_scale,mul_div_assoc] at b
  exact b

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
