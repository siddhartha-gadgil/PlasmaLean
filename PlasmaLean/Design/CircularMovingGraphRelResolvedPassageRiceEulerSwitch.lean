/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerTangency

/-! # Orientation of a simple zero in a local defining chart -/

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
    {t : ℝ} {f : ℝ → Space} {v₀ : Space}

/-- For the inner indicator an outward crossing has value one on the
left and zero on the right, away from the contact time. -/
def Out (A : Set Space) (f : ℝ → Space) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[≠] t, f s ∉ frontier A ∧ (f s ∈ A ↔ s < t)

def Inward (A : Set Space) (f : ℝ → Space) (t : ℝ) : Prop :=
  ∀ᶠ s in 𝓝[≠] t, f s ∉ frontier A ∧ (f s ∈ A ↔ t < s)

theorem direction {F : ℝ → ℝ} {u : ℝ} (h : HasDerivAt F u t) (v : F t = 0)
    (k : u ≠ 0) (a : ∀ᶠ s in 𝓝 t, f s ∈ frontier A ↔ F s = 0)
    (b : ∀ᶠ s in 𝓝 t, f s ∈ A ↔ F s < 0) :
    Out A f t ∨ Inward A f t := by
  have z : ∀ᶠ s in 𝓝[≠] t, f s ∉ frontier A ∧ (f s ∈ A ↔ F s < 0) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds a,
      eventually_nhdsWithin_of_eventually_nhds b,h.eventually_ne (c:=0) k] with s l m n
    exact ⟨fun r => n (l.mp r),m⟩
  have e (s : ℝ) : (s-t)*_root_.slope F t s = F s := by
    simpa [v] using sub_smul_slope F t s
  rcases lt_or_gt_of_ne k with l|l
  · right
    filter_upwards [z,h.tendsto_slope.eventually (gt_mem_nhds l)] with s m n
    refine ⟨m.1,m.2.trans ?_⟩
    rw [← e s]
    apply Iff.trans _ sub_pos
    exact ⟨fun u => lt_of_not_ge fun k => u.not_ge (mul_nonneg_of_nonpos_of_nonpos k n.le),
      fun u => mul_neg_of_pos_of_neg u n⟩
  left
  filter_upwards [z,h.tendsto_slope.eventually (lt_mem_nhds l)] with s m n
  refine ⟨m.1,m.2.trans ?_⟩
  rw [← e s,← zero_mul (_root_.slope F t s),mul_lt_mul_iff_of_pos_right n,sub_neg]

theorem switch {F : ℝ → ℝ} {u : ℝ} (h : HasDerivAt F u t) (v : F t = 0)
    (k : u ≠ 0) (a : ∀ᶠ s in 𝓝 t, f s ∈ frontier A ↔ F s = 0)
    (b : (∀ᶠ s in 𝓝 t, f s ∈ A ↔ 0 < F s) ∨
      (∀ᶠ s in 𝓝 t, f s ∈ A ↔ F s < 0)) :
    Out A f t ∨ Inward A f t := by
  rcases b with b|b
  · apply direction (F:=fun s => -F s) h.neg (by simp [v]) (neg_ne_zero.mpr k)
    · simpa only [neg_eq_zero] using a
    simpa only [neg_lt_zero] using b
  exact direction h v k a b

end Encounter

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
