/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.ExteriorPaper
public import PlasmaLean.Theory.Fields.ExteriorWinding

/-!
# Theorem 1.2 and Corollary 4.1 of the exterior-rigidity manuscript (N-221)

The geometric theorem `closedWinding_of_rotation` (default build) needs only a rotation
symmetry on an open vacuum region. Here the rotation is supplied in the two ways of the paper:

* `VacuumField.exterior_torus_classification` — Theorem 1.2: for an exterior field, weakly
  quasisymmetric on one nonempty open set, every embedded magnetic torus in the region has all
  its field lines closed, in one common nonzero lattice class, with the transform computed from
  that class (rotation from Theorem 1.1);
* `VacuumField.rank_torus_closed` — the same conclusion when `R(B)` vanishes on a nonempty open
  set (rotation from Theorem 2.2);
* `VacuumField.rank_dense_of_never_closes` — Corollary 4.1, the branch where one line on a
  magnetic torus never closes: then `S = {x ∈ D | R(B) x ≠ 0}` is open and dense in `D`.

The second branch of Corollary 4.1 (a line closing with `p ≠ 0` and `q ≠ 0` in the preferred
basis) needs the homological classification of the class, which is not formalized.

On-demand module (imports `ExteriorPaper`).
-/

open Set Filter Topology

@[expose] public section

namespace PlasmaLean.Fields.ExteriorTorusPaper

open PlasmaLean.Vacuum PlasmaLean.Fields.QSRank PlasmaLean.Contract PlasmaLean.Fields.MagTorus
open scoped RealInnerProductSpace

variable {D : Set Space} {B : Space → Space} {F : TorusFlow.P → Space}

theorem rotationSymmetry_of {a c : Space} (hB : VacuumField D B) (ha : ‖a‖ = 1)
    (h : ∀ x ∈ D, VectorField.lieBracket ℝ (fun y => cross a (y - c)) B x = 0 ∧
      ⟪cross a (x - c), B x⟫ = 0) : RotationSymmetry D B a c :=
  ⟨hB, fun h0 => by simp [h0] at ha, fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩

/-- **Theorem 1.2 (closure and winding), with the rotation from Theorem 1.1.** -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.exterior_torus_classification {U : Set Space}
    {ξ : Space → Space} {ψ : Space → ℝ} (hB : VacuumField D B)
    (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R) (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ))
    (hUD : U ⊆ D) (hU : IsOpen U) {x₀ : Space} (hx₀ : x₀ ∈ U) (h : WeakQS B ξ ψ U)
    (hψ : ∀ x ∈ U, ContDiffAt ℝ 2 ψ x) (hT : MagneticTorus D B F) :
    ClosedWinding D B F := by
  obtain ⟨c, a, ha, hrot⟩ := hB.exterior_rigidity_unit hD hR hext hdec
    ⟨F 0, hT.mem 0, hT.ne_zero 0⟩ hUD hU hx₀ h hψ
  exact closedWinding_of_rotation hT (rotationSymmetry_of hB ha hrot)

/-- **Theorem 1.2 (closure and winding), with the rotation from Theorem 2.2.** -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_torus_closed {U : Set Space}
    (hB : VacuumField D B) (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R)
    (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ)) (hU : IsOpen U) (hUD : U ⊆ D)
    {x₀ : Space} (hx₀ : x₀ ∈ U) (hU0 : ∀ x ∈ U, rankForm B x = 0)
    (hT : MagneticTorus D B F) : ClosedWinding D B F := by
  obtain ⟨c, a, ha, hrot⟩ := hB.rank_rigidity_unit hD hR hext hdec
    ⟨F 0, hT.mem 0, hT.ne_zero 0⟩ hU hUD hx₀ hU0
  exact closedWinding_of_rotation hT (rotationSymmetry_of hB ha hrot)

/-- **Corollary 4.1, the branch of a line that never closes.** For an exterior field with an
embedded magnetic torus carrying a field line that never returns to its start, the set
`S = {x ∈ D | R(B) x ≠ 0}` is open and dense in `D`. No quasisymmetry hypothesis is made, and
`R(B)` may vanish at points of the torus. -/
theorem _root_.PlasmaLean.Vacuum.VacuumField.rank_dense_of_never_closes
    (hB : VacuumField D B) (hD : IsPreconnected D) {R C : ℝ} (hR : 0 < R)
    (hext : {x : Space | R < ‖x‖} ⊆ D)
    (hdec : ∀ x : Space, R < ‖x‖ → ‖B x‖ ≤ C * ‖x‖ ^ (-3 : ℝ)) (hT : MagneticTorus D B F)
    {p : TorusFlow.P} {γ : ℝ → Space} (hγ0 : γ 0 = F p)
    (hγ : ∀ u, HasDerivAt γ (B (γ u)) u ∧ γ u ∈ D) (hnever : ∀ u ≠ 0, γ u ≠ γ 0) :
    IsOpen {x ∈ D | rankForm B x ≠ 0} ∧ D ⊆ closure {x ∈ D | rankForm B x ≠ 0} := by
  have hcont : ContinuousOn (rankForm B) D :=
    (analyticOnNhd_rankForm hB.analyticOnNhd).continuousOn
  refine ⟨hcont.isOpen_inter_preimage hB.isOpen isOpen_compl_singleton, fun x hx => ?_⟩
  rw [mem_closure_iff]
  intro o ho hxo
  by_contra hempty
  have hzero : ∀ y ∈ o ∩ D, rankForm B y = 0 := fun y hy => by
    by_contra hy0
    exact hempty ⟨y, hy.1, hy.2, hy0⟩
  obtain ⟨c, a, ha, hrot⟩ := hB.rank_rigidity_unit hD hR hext hdec
    ⟨F 0, hT.mem 0, hT.ne_zero 0⟩ (ho.inter hB.isOpen) inter_subset_right ⟨hxo, hx⟩ hzero
  exact not_rotation_of_never_closes hT hγ0 hγ hnever (rotationSymmetry_of hB ha hrot)

end PlasmaLean.Fields.ExteriorTorusPaper
