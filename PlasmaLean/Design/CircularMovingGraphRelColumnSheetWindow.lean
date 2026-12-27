/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetLift

/-! # Projection of a compact phase window to planar coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

open Change

namespace Sheet

open Cone

namespace Coordinates

variable (c : Coordinates)

open WeakSpin

variable {D : Set Point}

def base (D : Set Point) := c.reduced '' D

def sides (D : Set Point) := (fun z : Point => c.plane z.1) '' D

theorem base_compact (k : IsCompact D) : IsCompact (c.base D) :=
  k.image (by unfold reduced axial; fun_prop)

theorem side_compact (k : IsCompact D) : IsCompact (c.sides D) :=
  k.image (by unfold plane lateral; fun_prop)

theorem contained : D ⊆ c.window (c.sides D) (c.base D) :=
  fun x hx => ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩

theorem annulus {η R : ℝ} (s : ∀ z ∈ D, ‖z.2‖ ∈ Icc η R) :
    ∀ y ∈ c.base D, ‖y.2‖ ∈ Icc η R := by
  rintro _ ⟨x,hx,rfl⟩
  change ‖c.O x.2‖ ∈ _
  rw [LinearIsometryEquiv.norm_map]
  exact s x hx

theorem restrict_small {X : Type} [MeasurableSpace X] {μ σ : Measure X} {f : ℕ → X → ℝ}
    (a : SmallL1 μ f) (l : σ ≤ μ) : SmallL1 σ f :=
  ⟨fun n => (a.finite n).mono_measure l,
    squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _)
      (fun n => integral_mono_measure l (ae_of_all _ fun _ => abs_nonneg _) (a.finite n).abs)
      a.limit⟩

theorem initial (k : IsCompact D) {f : ℕ → Y → ℝ}
    (a : SmallL1 (volume.restrict (c.base D)) f) :
    SmallL1 (volume.restrict D) (fun n z => f n (c.reduced z)) :=
  let b := c.side_compact k
  restrict_small (lift_small b
    (c.local_chart b.measurableSet (c.base_compact k).measurableSet) a)
      (Measure.restrict_mono c.contained le_rfl)

theorem spacetime (k : IsCompact D) {f : ℕ → ℝ × Y → ℝ} {T : ℝ}
    (a : SmallL1 (zone T (c.base D)) f) :
    SmallL1 (localZone T D) (fun n z => f n (c.project z)) := by
  have b := c.side_compact k
  apply restrict_small (lift_small b
    (c.local_pack T b.measurableSet (c.base_compact k).measurableSet) a)
  unfold localZone
  rw [Measure.prod_restrict,Measure.prod_restrict]
  exact Measure.restrict_mono (prod_mono Subset.rfl c.contained) le_rfl

end Coordinates

end Sheet

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
