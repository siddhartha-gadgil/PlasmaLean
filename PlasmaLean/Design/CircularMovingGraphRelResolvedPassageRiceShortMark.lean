/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceShortPrice

/-! # The physical estimate on every protected marked surface -/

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

variable {k : Preparation} {j : Chart A X} {ξ : Zone k c 1} {δ η : ℝ}

open Detector
variable {B : Space → Space} {κ : Collar B} {U : Set Space} {N C H K : ℝ}

theorem QuickAt.reduce {a a' : ℝ} (h : QuickAt b W U w Λ a η)
    (l : a' ≤ a) : QuickAt b W U w Λ a' η := by
  intro L F K C A D S y hi α d r Q m o p f i σ s u
  obtain ⟨H,w,j,z⟩ := h m o p f i σ s u
  refine ⟨H,w,?_,z⟩
  filter_upwards [j] with z k
  have e := div_le_div_of_nonneg_right l (zero_le_one.trans u)
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (quick_mono e))) k

theorem mark_quick (j : Chart A X) (t : Turns A)
    (bd : frontier A ⊆ X '' angularCell)
    (sub : closure A ⊆ closure (PhaseData.core v.pair.S v.pair.w))
    (s : Surface κ v ε W (Set.range X) N)
    (b : Family J x (Spatial.chargeUnit ε) M 10) (e : 0 < η) :
    ∃ a > (0:ℝ), ∀ w : ℝ, ∀ᶠ Λ in atTop, QuickAt b W A w Λ a η := by
  obtain ⟨g⟩ := guard j.reg (bd.trans ((image_subset_range _ _).trans s.geom.marks))
  obtain ⟨a,p,q,r⟩ := common j g x e
  refine ⟨a,p,?_⟩
  intro w
  have m : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  filter_upwards [m.eventually r,m.eventually g.small,m.eventually g.safe,s.safe w]
    with Λ u l y h
  intro L F K C U D S z hi α d R Q c o f _ i σ abs ha
  have q' : expand Λ (closure A) ⊆ shieldInner v W w Λ :=
    fun _ v => c.preserved.clear.inner (sub v)
  have v := sample_dilation j t bd R c.preserved o q' s.geom.marks h (f i)
  exact Calibrated.bound p q abs (u i) ha s.geom.identifies h c o.regular
    (f i).toProcess v y l

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
