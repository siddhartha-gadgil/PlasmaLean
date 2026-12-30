/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateInterval

/-! # Fraction of one-orientation encounters returning in the rescaled window -/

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

variable {Q : Fin 4 → Measure Kinetic.Book} {r : Measurement d} {a₀ B η ε₀ : ℝ}

/-- Common rescaled delay endpoints for every thermal species. -/
def Fractions {k : Preparation} (x : Zone k c 1) (Q : Fin 4 → Measure Kinetic.Book)
    (α : Fin 6 → ℝ) (U : Set Space) (X : Gross.Angle → Space) (ℓ a₀ B η : ℝ) : Prop :=
  ∀ (i : Fin 4) (σ : ℝ), |σ| = 1 →
    let t := α i.castSucc.castSucc
    B ≤ t → ReturnWindow (Q i) (Gross.region U ℓ) i σ (a₀/t) (B/t) η (ℓ^2 * unitFlux x X i)

theorem Law.fractions (c : d.Preserved y r.cells) (e : EmbeddedTorus R Z)
    (f : Set.range (Forms.torusMap (Λ • R) (Λ • Z)) ⊆ shieldInner v W w Λ)
    (h : Law r (Gross.region (PhaseData.core R Z) (SI.light*Λ))
      ((SI.light*Λ) • Forms.torusMap R Z) Q)
    (u : Prompt Q (PhaseData.core R Z) α (SI.light*Λ) a₀ ε₀)
    (k : Delayed Q (PhaseData.core R Z) α (SI.light*Λ) B ε₀)
    (p : 0 < a₀) (g : a₀ < B) (l : 1 ≤ B)
    (price : ∀ i, ε₀ ≤ η/2 * unitFlux x (Forms.torusMap R Z) i) :
    Fractions x Q α (PhaseData.core R Z) (Forms.torusMap R Z) (SI.light*Λ) a₀ B η := by
  intro i σ s t w
  have z := mul_pos light_pos d.length
  have j := h.mark_count c e f i s
  have m : IsOpen (Gross.region (PhaseData.core R Z) (SI.light*Λ)) :=
    (Homeomorph.smulOfNeZero (SI.light*Λ) z.ne' : Space ≃ₜ Space).isOpenMap _
      (e.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _)
  have tpos : 0 < t := zero_lt_one.trans_le (l.trans w)
  have v : ε₀*(SI.light*Λ)^2 ≤ η/2 * ((SI.light*Λ)^2 * unitFlux x (Forms.torusMap R Z) i) :=
    (mul_le_mul_of_nonneg_right (price i) (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨_,i₁,j₁,k₁⟩ := u i σ s (l.trans w)
  obtain ⟨_,i₂,j₂,k₂⟩ := k i σ s w
  exact interval m.measurableSet (h.good i) (div_pos p tpos)
    (div_lt_div_of_pos_right g tpos) s
    (mul_pos (sq_pos_of_pos z) (div_pos (flux_positive x e i) (by norm_num)))
    j i₁ j₁ (k₁.trans v) i₂ j₂ (k₂.trans v)

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
