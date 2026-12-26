/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRecoveredNormal
public import PlasmaLean.Design.CircularMovingGraphMovedTrace
public import PlasmaLean.Design.CircularMovingGraphClosedSides

/-! # Tangency on all moved boundary components -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {W : Space → Space} {D : Set Space}


private theorem open_core (i : CurvedFace) : IsOpen (core i.R i.z) :=
  i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _

theorem RegularMove.tangent_core (h : RegularMove Ψ) (i : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z)))
    (op : IsOpen D) (sub : range (movedPoint Ψ i) ⊆ D) (cw : ContDiff ℝ 2 W)
    (nf : NoFlux (Ψ '' core i.R i.z) D W)
    (vac : VacuumField (interior (Ψ '' core i.R i.z) ∩ D) W) :
    ∀ q, ⟪W (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0 := by
  apply h.detect_normal i op sub cw
  intro φ c k s
  have t := Ψ.isOpenMap _ (open_core i)
  have e := nf.integral_div t.measurableSet (by rw [t.interior_eq]; exact subset_closure) op cw vac c k s
  rw [h.gauss i oi axis ci (A := fun x => φ x • W x) ((c.smul cw).of_le (by norm_num)),neg_eq_zero] at e
  exact e

theorem RegularMove.tangent_exterior (h : RegularMove Ψ) (i : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z)))
    (op : IsOpen D) (sub : range (movedPoint Ψ i) ⊆ D) (cw : ContDiff ℝ 2 W)
    (nf : NoFlux (Ψ '' (core i.R i.z)ᶜ) D W)
    (vac : VacuumField (interior (Ψ '' (core i.R i.z)ᶜ) ∩ D) W) :
    ∀ q, ⟪W (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0 := by
  apply h.detect_normal i op sub cw
  intro φ c k s
  have t := (Ψ.isClosedMap _ (open_core i).isClosed_compl).measurableSet
  have e := nf.integral_div t (by rw [← Ψ.image_interior,← Ψ.image_closure,exterior_closed i oi])
    op cw vac c k s
  have d : ContDiff ℝ 1 (fun x => φ x • W x) := (c.smul cw).of_le (by norm_num)
  rw [h.div_change (open_core i).measurableSet.compl d,
    exterior_gauss i oi axis ci
      (flux_divergence (h.smooth.of_le (by norm_num)) h.invert d).1
      (fluxPull_compact Ψ k.smul_right)] at e
  exact e

private theorem flux_off (h : RegularMove Ψ) (i : CurvedFace) {φ : Space → ℝ}
    (off : ∀ q, movedPoint Ψ i q ∉ tsupport φ) :
    movedFlux Ψ i (fun x => φ x • W x) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards with q
  rw [h.flux_eq,image_eq_zero_of_notMem_tsupport (off q),zero_smul,inner_zero_left,mul_zero]
  rfl

theorem RegularMove.tangent_shell (h : RegularMove Ψ) (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (axis : circle 0 ∈ core i.R i.z) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (op : IsOpen D) (si : range (movedPoint Ψ i) ⊆ D) (so : range (movedPoint Ψ o) ⊆ D)
    (cw : ContDiff ℝ 2 W) (nf : NoFlux (Ψ '' (core o.R o.z \ core i.R i.z)) D W)
    (vac : VacuumField (interior (Ψ '' (core o.R o.z \ core i.R i.z)) ∩ D) W) :
    (∀ q, ⟪W (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0) ∧
    (∀ q, ⟪W (movedPoint Ψ o q),movedNormal Ψ o q⟫ = 0) := by
  have sep : Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o)) := by
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ ⟨q,e⟩
    have a : i.toTestFace.map p ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr (mem_range_self p)
    exact pathComponentIn_subset (nest a) ⟨q,Ψ.injective e⟩
  have closed (j : CurvedFace) : IsClosed (range (movedPoint Ψ j)) := by
    rw [show movedPoint Ψ j = Ψ ∘ j.toTestFace.map from rfl,range_comp]
    exact Ψ.isClosedMap _ j.emb.periodicTorus.isCompact_range_torusMap.isClosed
  have eq (φ : Space → ℝ) (c : ContDiff ℝ 2 φ) (k : HasCompactSupport φ) (s : tsupport φ ⊆ D) :
      movedFlux Ψ i (fun x => φ x • W x) = movedFlux Ψ o (fun x => φ x • W x) := by
    have m := (open_core o).measurableSet.diff (open_core i).measurableSet
    have e := nf.integral_div (Ψ.measurableEmbedding.measurableSet_image' m)
      (by rw [← Ψ.image_interior,← Ψ.image_closure,shell_closed i o oi nest]
          exact image_mono (fun _ a => ⟨subset_closure a.1,a.2⟩)) op cw vac c k s
    have d : ContDiff ℝ 1 (fun x => φ x • W x) := (c.smul cw).of_le (by norm_num)
    rw [h.div_change m d,shell_gauss i o oi oo ci co axis nest
      (flux_divergence (h.smooth.of_le (by norm_num)) h.invert d).1,sub_eq_zero] at e
    exact e
  constructor
  · apply h.detect_normal i (op.sdiff (closed o))
      (fun _ m => ⟨si m,disjoint_left.mp sep m⟩) cw
    intro φ c k s
    rw [eq φ c k (fun _ m => (s m).1)]
    exact flux_off h o (fun q m => (s m).2 (mem_range_self q))
  · apply h.detect_normal o (op.sdiff (closed i))
      (fun _ m => ⟨so m,disjoint_left.mp sep.symm m⟩) cw
    intro φ c k s
    rw [← eq φ c k (fun _ m => (s m).1)]
    exact flux_off h i (fun q m => (s m).2 (mem_range_self q))

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
