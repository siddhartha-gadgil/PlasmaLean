/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerValues
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceSurvey

/-! # True encounters on both protected tori for the same measured realization -/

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
variable {P : Fin 4 → Measure Kinetic.Book} {r : Measurement d}

theorem transverse_core (r : Measurement d) (h : d.Preserved y r.cells)
    (p : ∀ i, Kinetic.Dynamics D r.system i (P i)) (e : EmbeddedTorus R Z)
    (ne : (PhaseData.core R Z).Nonempty) (k : Bornology.IsBounded (PhaseData.core R Z))
    (q : expand Λ (closure (PhaseData.core R Z)) ⊆ shieldInner v W w Λ) :
    ∀ i, ∀ᵐ z ∂P i, Good (Gross.region (PhaseData.core R Z) (SI.light*Λ)) i z := by
  let C := SI.light*Λ
  have u : 0 < C := mul_pos light_pos d.length
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero C u.ne'
  have b : closure (H '' PhaseData.core R Z) ⊆ protectedSI v W w Λ := by
    rw [← H.image_closure]
    exact physical_region d.length q
  have a : Cuts.Regular (Gross.region (PhaseData.core R Z) C) := by
    have t := Gross.regular 0 u (regular_core e k.isCompact_closure)
    have f : Gross.resize 0 C = (fun x : Space => C • x) := by funext x; simp [Gross.resize]
    rwa [f] at t
  exact fun i => good r h a b (p i) (Turns.scale (turns_torus e k.isCompact_closure ne) u)

def Both (r : Measurement d) (P : Fin 4 → Measure Kinetic.Book) : Prop :=
  let C := SI.light * Λ
  Law r (Gross.region (PhaseData.core v.pair.R v.pair.z) C)
      (C • Forms.torusMap v.pair.R v.pair.z) P ∧
    Law r (Gross.region (PhaseData.core v.pair.S v.pair.w) C)
      (C • Forms.torusMap v.pair.S v.pair.w) P

theorem device (r : Measurement d) (h : d.Preserved y r.cells)
    (o : ObservationDomain v W w Λ A D) (p : ∀ i, Kinetic.Dynamics D r.system i (P i)) :
    Both r P := by
  obtain ⟨a,c⟩ := Tally.device r h o p
  have b : Bornology.IsBounded (PhaseData.core v.pair.S v.pair.w) :=
    v.v.dom.ci.isBounded.subset (subset_closure.trans (v.markers.inside.trans subset_closure))
  have n : (PhaseData.core v.pair.R v.pair.z).Nonempty := by
    obtain ⟨k,_⟩ := v.markers.growth (regular_core v.v.dom.inner v.v.dom.ci)
    by_contra! h
    simp [h] at k
  exact ⟨⟨a,transverse_core r h p v.pair.one.emb n (b.subset v.pair.strict.subset)
      (fun _ k => h.clear.inner (subset_closure (v.pair.nest k)))⟩,
    ⟨c,transverse_core r h p v.pair.two.emb (n.mono v.pair.strict.subset) b h.clear.inner⟩⟩

/-- No change of realization is needed to add the pathwise identification
and all marked Rice identities to an existing contact survey. -/
theorem survey (h : d.Preserved y r.cells)
    (o : ObservationDomain v W w Λ A D) {l frac joules : ℝ}
    (a : r.ContactSurvey D l frac joules P) : Both r P :=
  device r h o fun i => (a.laws i).elim fun _ z => z.toDynamics

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
