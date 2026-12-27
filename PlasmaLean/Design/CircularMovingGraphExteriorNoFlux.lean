/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStackClassical

/-! # Exterior no-flux transport uniformly in the reference field -/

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
open AmbientShift Fields.QSRank
open scoped ContDiff

/-- A tangent, divergence-free exterior field has zero flux against compact tests. -/
theorem exterior_no_flux (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z))) {K : Set Space} {B : Space → Space}
    (reg : LocalRegular (core o.R o.z)ᶜ (interior K) B)
    (div : ∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, fieldDiv B x = 0)
    (tan : ∀ q, ∃ y, fderiv ℝ o.toTestFace.map q y = B (o.toTestFace.map q)) :
    NoFlux (core o.R o.z)ᶜ (interior K) B := by
  have axis : circle 0 ∈ core o.R o.z := by
    obtain ⟨δ,pδ,r⟩ := oo
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(r _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have op : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have eo : range o.toTestFace.map ⊆ (core o.R o.z)ᶜ :=
    fun _ m h => pathComponentIn_subset h m
  intro f c k sub
  obtain ⟨Y,d,hk,e,t⟩ := reg.flux_test op.isClosed_compl Subset.rfl
    op.measurableSet.compl div c k sub
  rw [e,exterior_gauss o oo axis co d hk]
  apply t o eo
  intro q
  obtain ⟨y,h⟩ := tan q
  rw [← h,o.normal]

/-- The smallness neighborhood depends on the displacement family alone. -/
theorem exterior_no_flux_uniform {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : X →ₗ[ℝ] (Space → Space)) {L K : Set Space}
    (cp : IsCompact L) (sub : L ⊆ interior K)
    (sm : ContDiff ℝ 2 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (o : CurvedFace) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z))) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ Ψ : Space ≃ₜ Space, (∀ y, Ψ y = y + D x y) →
    RegularMove Ψ → ∀ B : Space → Space, LocalRegular (core o.R o.z)ᶜ (interior K) B →
    (∀ y ∈ (core o.R o.z)ᶜ ∩ interior K, fieldDiv B y = 0) →
    (∀ q, ∃ y, fderiv ℝ o.toTestFace.map q y = B (o.toTestFace.map q)) →
    ∀ v, WeakCorrection D (core o.R o.z)ᶜ B x v →
      NoFlux (Ψ '' (core o.R o.z)ᶜ) (interior K) (transported Ψ (B + v.val)) := by
  have op : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  obtain ⟨M,_,em⟩ := graph_metric D cp sm fix
  filter_upwards [em] with x mx Ψ e h B reg div tan v sol
  exact (exterior_no_flux o oo co reg div tan).transport D reg
    (closure_minimal Subset.rfl op.isClosed_compl) op.measurableSet.compl e
    (h.smooth.of_le (by norm_num)) h.invert mx (fun y hy => fix x y (mt (@sub y) hy)) sol

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
