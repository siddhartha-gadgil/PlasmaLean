/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallLocalShape

/-! # Gauss identities for weak shape fluxes on all three regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {X : Space → Space} {m : ℝ}
private theorem op_core (i : CurvedFace) : IsOpen (core i.R i.z) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

private theorem core_face (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (q : Plane) :
    i.toTestFace.map q ∈ closure (core i.R i.z) := by
  rw [i.closure_core_eq oi]
  exact Or.inr (mem_range_self q)

theorem Approximates.inner (r : RegularMove Ψ)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z)))
    (a : Approximates (Ψ '' core i.R i.z) V X m) :
    m = -movedFlux Ψ i X := by
  have inc (q) : movedPoint Ψ i q ∈ closure (Ψ '' core i.R i.z) := by
    rw [← Ψ.image_closure]
    exact mem_image_of_mem _ (core_face i oi q)
  obtain ⟨Y,c,t,h⟩ := a
  refine tendsto_nhds_unique t ((h Ψ i r inc).neg.congr' ?_)
  filter_upwards with n
  exact (r.gauss i oi axis ci (c n).1).symm

theorem Approximates.middle (r : RegularMove Ψ)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (co : IsCompact (closure (core o.R o.z))) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a : Approximates (Ψ '' (core o.R o.z \ core i.R i.z)) V X m) :
    m = movedFlux Ψ i X - movedFlux Ψ o X := by
  let D := Ψ '' (core o.R o.z \ core i.R i.z)
  have sub : Ψ '' (closure (core o.R o.z) \ core i.R i.z) ⊆ closure D := by
    unfold D
    rw [← Ψ.image_closure,← shell_closed i o oi nest]
    exact image_mono (closure_mono interior_subset)
  have ii (q) : movedPoint Ψ i q ∈ closure D := sub (mem_image_of_mem _
    ⟨subset_closure (nest (core_face i oi q)),disjoint_left.mp i.core_off.symm (mem_range_self q)⟩)
  have io (q) : movedPoint Ψ o q ∈ closure D := sub (mem_image_of_mem _
    ⟨core_face o oo q,fun m => disjoint_left.mp o.core_off.symm (mem_range_self q)
      (nest (subset_closure m))⟩)
  obtain ⟨Y,c,t,h⟩ := a
  refine tendsto_nhds_unique t (((h Ψ i r ii).sub (h Ψ o r io)).congr' ?_)
  filter_upwards with n
  symm
  rw [r.div_change ((op_core o).measurableSet.diff (op_core i).measurableSet) (c n).1]
  exact shell_gauss i o oi oo ci co axis nest
    (flux_divergence (r.smooth.of_le (by norm_num)) r.invert (c n).1).1

theorem Approximates.outer (r : RegularMove Ψ)
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z))) {W : Set Space}
    (ow : IsOpen W) (sw : Ψ '' closure (core o.R o.z) ⊆ W)
    (kv : HasCompactSupport V) (supp : tsupport V ⊆ W)
    (a : Approximates (W \ Ψ '' core o.R o.z) V X m) :
    m = movedFlux Ψ o X := by
  let D := W \ Ψ '' core o.R o.z
  have mo := (Ψ.isOpenMap _ (op_core o)).measurableSet
  have md : MeasurableSet D := ow.measurableSet.diff mo
  have inc (q) : movedPoint Ψ o q ∈ closure D := by
    apply subset_closure
    refine ⟨sw (mem_image_of_mem _ (core_face o oo q)),?_⟩
    rintro ⟨y,hy,ey⟩
    exact disjoint_left.mp o.core_off.symm (mem_range_self q) ((show y = o.toTestFace.map q from Ψ.injective ey) ▸ hy)
  obtain ⟨F,cf,t,h⟩ := a
  refine tendsto_nhds_unique t ((h Ψ o r inc).congr' ?_)
  filter_upwards with n
  let Y := F n
  have s : tsupport Y ⊆ tsupport V := (cf n).2
  have c : ContDiff ℝ 1 Y := (cf n).1
  have k : HasCompactSupport Y := kv.isCompact.of_isClosed_subset (isClosed_tsupport _) s
  have loc : (∫ x in D, fieldDiv Y x) = ∫ x in Ψ '' (core o.R o.z)ᶜ, fieldDiv Y x := by
    rw [image_compl_eq Ψ.bijective,← integral_indicator md,← integral_indicator mo.compl]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx,indicator_of_mem (show x ∈ (Ψ '' core o.R o.z)ᶜ from hx.2)]
    rw [indicator_of_notMem hx]
    by_cases hu : x ∈ (Ψ '' core o.R o.z)ᶜ
    · rw [indicator_of_mem hu]
      have z : x ∉ tsupport Y := fun m => hx ⟨supp (s m),hu⟩
      rw [fieldDiv,(notMem_tsupport_iff_eventuallyEq.mp z).fderiv_eq]
      simp [divOp]
    rw [indicator_of_notMem hu]
  have ga : (∫ x in Ψ '' (core o.R o.z)ᶜ, fieldDiv Y x) = movedFlux Ψ o Y := by
    rw [r.div_change (op_core o).measurableSet.compl c]
    exact exterior_gauss o oo axis co
      (flux_divergence (r.smooth.of_le (by norm_num)) r.invert c).1 (fluxPull_compact Ψ k)
  exact (loc.trans ga).symm

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
