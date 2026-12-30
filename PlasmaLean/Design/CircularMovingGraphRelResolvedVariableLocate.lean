/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariablePrice

/-! # Geometric collars at finite regularity -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
namespace Interface
open InnerProductSpace
variable {O V : Set Space} {b : Dilute.FirstFlux.Surface O}
    {d : Space → ℝ} {x y n : Space} {R K δ : ℝ}

variable {B : Space → Space} {k : Collar B}

/-- Exactly one spatial derivative is needed. The defining level of a
pressure face and its ambient tangent field have this much regularity. -/
structure RegularCollar (k : Collar B) : Prop where
  level : ∀ x ∈ k.Ω, ContDiffAt ℝ 1 k.h x
  correction : ∀ x ∈ k.Ω, ContDiffAt ℝ 1 (corrector B k.g) x

structure Located (k : Collar B) (V U : Set Space) (H : ℝ) : Prop where
  regular : RegularCollar k
  cover : U ⊆ k.sheet
  compact : IsCompact (closure k.Ω)
  inside : closure k.Ω ⊆ V
  positive : 0 < H
  strips : ∀ u ∈ Icc (0:ℝ) (1/2), volume.real (k.strip u) ≤ H*u

theorem locate (g : Level b d) (o : IsOpen V) (f : frontier O ⊆ V)
    (m : ContDiffOn ℝ 1 B V)
    (nz : ∀ x ∈ frontier O, B x ≠ 0)
    (tg : ∀ x ∈ frontier O, ⟪B x,gradient (scaledLevel d) x⟫ = 0) :
    ∃ k : Collar B, ∃ H, Located k V (frontier O) H ∧ k.h = scaledLevel d := by
  let h := scaledLevel d
  let W := (V ∩ interior {x | B x ≠ 0}) ∩ near_level b.F h
  have j : IsOpen W := (o.inter isOpen_interior).inter isOpen_interior
  have i : W ⊆ V := fun _ t => t.1.1
  have n : ∀ x ∈ W, B x ≠ 0 := fun _ t => interior_subset t.1.2
  have v : W ⊆ near_level b.F h := fun _ t => t.2
  have s : frontier O ⊆ W := fun _ u => ⟨⟨f u,mem_interior_iff_mem_nhds.mpr
    ((m.continuousOn.continuousAt (o.mem_nhds (f u))).eventually_ne (nz _ u))⟩,
    neighborhood g u⟩
  have a : IsCompact (Set.range b.F) := by
    rw [← g.front]
    exact isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_frontier,b.regular.bd.closure.subset frontier_subset_closure⟩
  rw [g.front] at s tg
  obtain ⟨δ,p,k⟩ := a.exists_cthickening_subset_open j s
  let D := thickening δ (Set.range b.F)
  have z : closure D ⊆ cthickening δ (Set.range b.F) :=
    closure_minimal (thickening_subset_cthickening ..) isClosed_cthickening
  have cp := a.cthickening.of_isClosed_subset isClosed_closure z
  have inc := z.trans k
  have u : Set.range b.F ⊆ D := self_subset_thickening p _
  have c := scaled_regular g
  have m' := m.mono i
  obtain ⟨A,pa,C,pc,l⟩ := corrector_bounds cp j inc m' n c
  obtain ⟨G,pg,r⟩ := tangential_bound cp j inc m' n c (u.trans subset_closure) (inc.trans v) tg
  let t : Collar B := ⟨D,h,gradient h,δ,A,C,G,p,pa,pc,pg,isOpen_thickening,c.continuous.continuousOn,
    at_edge (inc.trans v),m'.continuousOn.mono (subset_closure.trans inc),
    fun _ x => n _ (inc (subset_closure x)),
    fun x _ => (c.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt,
    fun _ x => (regular_corrector j m' n c (inc (subset_closure x))).differentiableAt one_ne_zero,
    fun _ x => (l _ (subset_closure x)).1,fun _ x => (l _ (subset_closure x)).2,
    fun _ x => r _ (subset_closure x)⟩
  obtain ⟨H,pH,aH⟩ := price (k:=t) g cp (inc.trans v)
  refine ⟨t,H,⟨⟨fun _ _ => (c.of_le (by norm_num)).contDiffAt,
    fun _ x => regular_corrector j m' n c (inc (subset_closure x))⟩,?_,cp,inc.trans i,pH,aH⟩,rfl⟩
  rw [g.front]
  rintro _ ⟨q,rfl⟩
  exact ⟨u (mem_range_self q),scaled_front g q⟩

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
