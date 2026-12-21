/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCore
public import PlasmaLean.Theory.Contract.FieldTorusBarrier
public import PlasmaLean.Theory.Fields.FieldLineExistence

/-! # Existence, uniqueness and confinement of two-sided field lines -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Contract Forms Fields
variable {p : Poly}


variable {R z : ℝ → ℝ → ℝ} {ι a ε L : ℝ}

/-- Interior defined by paths in the complement, with a compact containing
tube, no crossing even for local solutions, and two-sided global existence. -/
structure ConfiningCore (B : Euclid3 → Euclid3) (R z : ℝ → ℝ → ℝ) (a ε : ℝ) : Prop where
  op : IsOpen (core R z)
  connected : IsPathConnected (core R z)
  inner : {x | Metric.infDist x mirrorAxis < a} ⊆ core R z
  outer : core R z ⊆ {x | Metric.infDist x mirrorAxis < ε}
  compact : IsCompact (closure (core R z))
  regular : closure (core R z) ⊆ domain
  invariant : ODEGlobal.LocallyInvariant B (core R z)
  global : ∀ x ∈ core R z, (∃! γ : ℝ → Euclid3, γ 0 = x ∧ IsFieldLine B γ) ∧
    ∀ γ, γ 0 = x → IsFieldLine B γ → ∀ t, γ t ∈ core R z

theorem confining_core (hh : IsHarmonic p) (h : IrrationalTorus p R z ι)
    (ap : 0 < a) (lo : IsLeast (range (torusRadius R z)) a)
    (hi : ∀ q, torusRadius R z q < ε) (small : ε < 1) (hl : 0 < L) :
    ConfiningCore (L • target p) R z a ε := by
  have lower (q) : a ≤ torusRadius R z q := lo.2 (mem_range_self q)
  have inner := core_inner lower
  have ep := ap.trans_le ((lower 0).trans (hi 0).le)
  have outer := core_outer h ep small hi
  have cl : closure (core R z) ⊆ {x | Metric.infDist x mirrorAxis ≤ ε} :=
    closure_minimal (fun _ hx => (show Metric.infDist _ mirrorAxis < ε from outer hx).le)
      (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
  have comp := (tube_compact ε).of_isClosed_subset isClosed_closure cl
  have sub := cl.trans (tube_domain small)
  have tor := h.2.1 L hl
  have vac := amplitude_vacuum hh L
  have cb := vac.contDiffOn.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)
  have surf : range (torusMap R z) ⊆ domain := by
    rintro _ ⟨q,rfl⟩
    exact tube_domain small (hi q).le
  have inv : ODEGlobal.LocallyInvariant (L • target p) (core R z) := by
    intro u v γ hu hv start d t ht
    have zero : 0 ∈ Icc u v := ⟨hu,hv⟩
    have off := tor.no_crossing vac.isOpen surf cb zero d (pathComponentIn_subset start)
    have join := ((convex_Icc u v).isPathConnected ⟨0,zero⟩).joinedIn _ zero _ ht
    have c : ContinuousOn γ (Icc u v) := fun x hx => (d x hx).continuousAt.continuousWithinAt
    exact JoinedIn.trans start ((join.map c).mono (image_subset_iff.mpr fun _ hx => off _ hx))
  have axis : circle 0 ∈ core R z := inner (by simpa [circle_zero_distance] using ap)
  exact ⟨tor.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _,
    isPathConnected_pathComponentIn (pathComponentIn_subset axis),inner,outer,comp,sub,inv,
    fun _ hx => ODEGlobal.existsUnique_global vac.isOpen cb comp sub subset_closure inv hx⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
