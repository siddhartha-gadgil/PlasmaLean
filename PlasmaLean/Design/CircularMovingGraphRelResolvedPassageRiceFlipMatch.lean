/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceFlipLocal

/-! # Equivalence of detector and physical side switches inside a buffered patch -/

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


open Resolved.Maximal
variable {r : Measurement d} {A₀ D₀ U : Set Space} {G : ℝ → Phase → ℝ}
  {a₀ b₀ : I} {s δ η C : ℝ} {χ h : Space → ℝ} {u₀ : Jet Phase}

/-- Agreement of the two side partitions, allowing a reversal of both signs. -/
def Aligned (h : Space → ℝ) (A₀ A : Set Space) (ℓ : ℝ) :=
  ∀ x y : Space,
    ℓ⁻¹ • x ∈ cthickening (SI.light*10/ℓ) A₀ →
    ℓ⁻¹ • y ∈ cthickening (SI.light*10/ℓ) A₀ →
    x ∉ frontier A → y ∉ frontier A →
      ((0 < h (ℓ⁻¹ • x) ↔ 0 < h (ℓ⁻¹ • y)) ↔ (x ∈ A ↔ y ∈ A))

theorem held_active (m : Bin.Held z) (j : Short ℓ z) (q : t ∈ I) :
    ∃ u ∈ live z, travel z u = travel z t := by
  by_cases b : t ≤ (z first).1
  · exact ⟨_,left_mem_Icc.mpr j.order,j.enter.trans (m.enter t q b).symm⟩
  by_cases c : t ≤ (z last).1
  · exact ⟨_,⟨le_of_not_ge b,c⟩,rfl⟩
  exact ⟨_,right_mem_Icc.mpr j.order,j.leave.trans (m.leave t q (le_of_not_ge c)).symm⟩

theorem held_distance (m : Bin.Held z) (j : Short ℓ z) (a : s ∈ I) (b : t ∈ I) :
    dist (trace ℓ z s) (trace ℓ z t) ≤ SI.light*10/ℓ := by
  obtain ⟨u,h,r⟩ := held_active m j a
  obtain ⟨w,k,l⟩ := held_active m j b
  simpa only [trace,particlePosition,r,l] using j.distance u h w k

theorem aligned_gap (e : Aligned h A₀ A ℓ)
    (m : Bin.Held z) (j : Short ℓ z) (ht : t ∈ I)
    (a : particlePosition z a₀ ∉ frontier A) (b : particlePosition z t ∉ frontier A) :
    patchGap a₀ A₀ ℓ (heightSign (atScale h ℓ)) (atScale h ℓ) z t ≤
      |side A z t - side A z a₀| := by
  unfold patchGap
  split
  next q =>
    have v := e _ _ (self_subset_cthickening _ q)
      (mem_cthickening_of_dist_le _ _ _ _ q (held_distance m j a₀.property ht)) b a
    change (0 < h (trace ℓ z t) ↔ 0 < h (trace ℓ z a₀)) ↔ _ at v
    change |(if 0 < h (trace ℓ z t) then (1:ℝ) else 0) -
        (if 0 < h (trace ℓ z a₀) then (1:ℝ) else 0)| ≤ _
    by_cases r : particlePosition z t ∈ A <;> by_cases s : particlePosition z a₀ ∈ A <;>
      by_cases u : 0 < h (trace ℓ z t) <;> by_cases w : 0 < h (trace ℓ z a₀) <;>
        norm_num [r,s,u,w] at v <;> norm_num [side,r,s,u,w]
  exact abs_nonneg _

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
