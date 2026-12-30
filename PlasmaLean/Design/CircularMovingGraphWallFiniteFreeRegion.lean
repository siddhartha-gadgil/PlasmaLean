/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditTransfer
public import PlasmaLean.Design.CircularMovingGraphSolidBoundary

/-! # Uniqueness of the bounded side for arbitrary common lifts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {U V S : Set Space}

private def Flat (S : Set Space) :=
  ∀ x ∈ S, ∃ e : OpenPartialHomeomorph Space ((ℝ × ℝ) × ℝ),
    x ∈ e.source ∧ ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0

private theorem sides (conn : IsPreconnected S) (fl : Flat S)
    (op : IsOpen U) (cp : IsCompact (closure U)) (ne : U.Nonempty)
    (off : ∀ x ∈ U, x ∉ S) (fr : frontier U ⊆ S) :
    S ⊆ closure U ∧ S ⊆ closure (closure U)ᶜ := by
  apply Lorentz.both_sides conn op ne _ off fr fl
  by_contra! e
  exact cp.ne_univ (by simpa using congrArg (fun s : Set Space => sᶜ) e)

/-- Open bounded regions with the same connected locally flat boundary must
meet. Otherwise both local sides are filled, leaving no exterior near the
boundary of their bounded union. -/
private theorem sides_meet (conn : IsPreconnected S) (fl : Flat S) (ne : S.Nonempty)
    (op : IsOpen U) (cp : IsCompact (closure U)) (nu : U.Nonempty)
    (off : ∀ x ∈ U, x ∉ S) (fr : frontier U ⊆ S)
    (op' : IsOpen V) (cp' : IsCompact (closure V)) (nv : V.Nonempty)
    (off' : ∀ x ∈ V, x ∉ S) (fr' : frontier V ⊆ S) : (U ∩ V).Nonempty := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨e,he,z⟩ := fl x hx
  obtain ⟨a,b⟩ := sides conn fl op cp nu off fr
  obtain ⟨c,d⟩ := sides conn fl op' cp' nv off' fr'
  have both : IsCompact (closure (U ∪ V)) := by
    rw [closure_union]
    exact cp.union cp'
  have avoid : ∀ x ∈ U ∪ V, x ∉ S := fun y h => h.elim (off y) (off' y)
  have fru : frontier (U ∪ V) ⊆ S :=
    (frontier_union_subset _ _).trans (union_subset (inter_subset_left.trans fr)
      (inter_subset_right.trans fr'))
  obtain ⟨inside,outside⟩ := sides conn fl (op.union op') both (nu.mono subset_union_left)
    avoid fru
  have same (P : Space → Prop) (h : ∀ᶠ y in 𝓝 x, y ∈ U ↔ P y)
      (k : ∀ᶠ y in 𝓝 x, y ∈ V ↔ P y) : (U ∩ V).Nonempty := by
    obtain ⟨y,⟨m,n⟩,u⟩ := mem_closure_iff_nhds.mp (a hx) _ (h.and k)
    exact ⟨y,u,n.mpr (m.mp u)⟩
  have bad (h : ∀ᶠ y in 𝓝 x, (e y).2 ≠ 0 → y ∈ U ∪ V) : False := by
    obtain ⟨y,⟨m,n⟩,u⟩ := mem_closure_iff_nhds.mp (outside hx) _
      (inter_mem (e.open_source.mem_nhds he) h)
    exact u (by
      by_cases t : (e y).2 = 0
      · exact inside ((z y m).mpr t)
      exact subset_closure (n t))
  rcases Lorentz.oriented_side op off fr a b e he z hx with p|p <;>
    rcases Lorentz.oriented_side op' off' fr' c d e he z hx with q|q
  · exact same _ p q
  · apply False.elim ∘ bad
    filter_upwards [p,q] with y t u
    exact fun w => (lt_or_gt_of_ne w).elim (fun v => Or.inr (u.mpr v)) (fun v => Or.inl (t.mpr v))
  · apply False.elim ∘ bad
    filter_upwards [p,q] with y t u
    exact fun w => (lt_or_gt_of_ne w).elim (fun v => Or.inl (t.mpr v)) (fun v => Or.inr (u.mpr v))
  exact same _ p q

private theorem include_side (op : IsOpen U) (fr : frontier U ⊆ S)
    (conn : IsPreconnected V) (off : ∀ x ∈ V, x ∉ S) (hit : (V ∩ U).Nonempty) : V ⊆ U := by
  apply conn.subset_of_closure_inter_subset op hit
  rintro x ⟨cl,hx⟩
  by_contra no
  exact off x hx (fr (by rw [op.frontier_eq]; exact ⟨cl,no⟩))

/-- Any two ambient homeomorphisms agreeing on a bounded core's torus
carry that core onto the very same region. -/
theorem image_core {R z : ℝ → ℝ → ℝ} {Φ χ : Space ≃ₜ Space}
    (h : EmbeddedTorus R z) (cp : IsCompact (closure (core R z)))
    (ne : (core R z).Nonempty) (e : EqOn Φ χ (range (torusMap R z))) :
    Φ '' core R z = χ '' core R z := by
  let T := range (torusMap R z)
  let F := Φ.trans χ.symm
  have fix : EqOn F id T := fun x hx => by
    change χ.symm (Φ x) = x
    rw [e hx,χ.symm_apply_apply]
  have eq : F '' T = T := (fix.image_eq).trans (image_id T)
  have fl : Flat T := fun _ hx => by
    obtain ⟨g,n,m,_⟩ := h.flatten hx
    exact ⟨g,n,m⟩
  have conn : IsPreconnected T := isPreconnected_range h.periodicTorus.continuous_torusMap
  have op : IsOpen (core R z) := h.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have a : IsPreconnected (core R z) :=
    (isPathConnected_pathComponentIn (pathComponentIn_nonempty_iff.mp ne)).isConnected.isPreconnected
  have fr := Solid.boundary h cp ne
  have off : ∀ x ∈ core R z, x ∉ T := fun _ hx => pathComponentIn_subset hx
  have b := a.image F F.continuous.continuousOn
  have fr' : frontier (F '' core R z) = T := by rw [← F.image_frontier,fr]; exact eq
  have off' : ∀ x ∈ F '' core R z, x ∉ T := by
    rintro _ ⟨x,hx,rfl⟩ s
    apply off x hx
    exact F.injective.mem_set_image.mp (eq.symm ▸ s)
  have op' := F.isOpenMap _ op
  have cp' : IsCompact (closure (F '' core R z)) := by
    rw [← F.image_closure]
    exact cp.image F.continuous
  have hit := sides_meet conn fl (range_nonempty _) op cp ne off fr.subset op' cp' (ne.image F)
    off' fr'.subset
  have same : F '' core R z = core R z := Subset.antisymm
    (include_side op fr.subset b off' (by rw [inter_comm]; exact hit))
    (include_side op' fr'.subset a off hit)
  have right := congrArg (fun s : Set Space => χ '' s) same
  simp only [image_image,F,Homeomorph.trans_apply,Homeomorph.apply_symm_apply] at right
  exact right

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
