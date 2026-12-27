/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallLoadLow

/-! # Wall estimates for independent continuous normal heights -/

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
namespace CurvedFace

/-- The closed tests are independent on the three regions. -/
structure LoadBounds (j i : CurvedFace) (Φ Ψ : Plane → ℝ) (L R : ℝ) (D : Set Space) : Prop where
  inner : Continuous Φ
  outer : Continuous Ψ
  nonneg : 0 ≤ R
  first : ∀ A, ClosedTest (closure (core j.R j.z)) A →
    (j.loadInnerResponse Φ L A)^2 ≤ R * ∫ x in core j.R j.z, ‖A x‖^2
  middle : ∀ A, ClosedTest (closure (middleDomain j i)) A →
    (j.loadResponse Φ L A - i.loadInnerResponse Ψ L A)^2 ≤ R * ∫ x in middleDomain j i, ‖A x‖^2
  last : ∀ A, ClosedTest (closure D) A →
    (i.loadResponse Ψ L A)^2 ≤ R * ∫ x in D, ‖A x‖^2

theorem loadOuter (j i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (off : Disjoint (range j.toTestFace.map) (range i.toTestFace.map))
    {ε : ℝ} (pe : 0 < ε) :
    ∃ (V : Set Space) (K : ℝ), IsOpen V ∧ range i.toTestFace.map ⊆ V ∧ 0 < K ∧
    ∀ D ⊆ (core i.R i.z)ᶜ, MeasurableSet D → IsCompact (closure D) → closure D ⊆ V →
    ∀ (Φ Ψ : Plane → ℝ) (L R : ℝ), 0 < L → LoadBounds j i Φ Ψ L R D →
      i.loadOuterEstimate Ψ (normalizeCost L R) ε K := by
  obtain ⟨s,A,ps,pa,inside⟩ := i.loadInward_direction oi
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed off
  obtain ⟨r,B,pr,pb,outside⟩ := i.loadOutward_direction oi
    (K := (∅ : Set Space)) isClosed_empty (by simp)
  obtain ⟨S,η,pη,get⟩ := i.loadInner_control
    (show 0 < max A B from pa.trans_le (le_max_left _ _)) pe
  obtain ⟨δ,K,pδ,pk,ctrl⟩ := get B s r r (fun _ => 0) pb ps pr pr
  obtain ⟨V,ov,sv,low⟩ := i.loadVacuum_low S pη
  refine ⟨V,K,ov,sv,pk,?_⟩
  intro D sd md cp sub Φ Ψ L R pl m
  have hr := m.nonneg
  have en : 0 ≤ normalizeCost L R := by unfold normalizeCost; positivity
  have op (k : CurvedFace) : IsOpen (core k.R k.z) :=
    k.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have x := inside (middleDomain j i) (fun _ h => h.1)
    ((op i).measurableSet.diff (op j).measurableSet) L pl R hr Ψ m.outer (by
      intro A t z
      have vanish : j.loadResponse Φ L A = 0 := by
        have zero (q) : A (j.toTestFace.map q) = 0 := z _ (mem_range_self q)
        simp [loadResponse,loadSurfaceRate,zero]
      have b := m.middle A (test_restrict t _)
      rwa [vanish,zero_sub,neg_sq] at b)
  have y := outside D sd md L pl R hr Ψ m.outer
    (fun A t _ => m.last A (test_restrict t _))
  refine ctrl Ψ _ 0 m.outer en le_rfl (mul_nonneg pδ.le en)
    (low D cp sub Ψ L R m.outer pl hr m.last)
    (x.enlarge pa en ps (le_max_left _ _) le_rfl) y ?_
  intro U du F a per
  simpa only [zero_mul, mul_zero, add_zero, loadObserve] using
    y.enlarge pb en pr (le_max_right A _) le_rfl U du F a per

end CurvedFace
end Persist
end PlasmaLean.Circular.Construction.Flow
