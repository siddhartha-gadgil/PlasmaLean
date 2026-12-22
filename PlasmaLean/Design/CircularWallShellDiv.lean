/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallClearance

/-! # Weak divergence on a shell including its outer boundary -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter PhaseData Stress

theorem core_closure_ae {R z : ℝ → ℝ → ℝ} (i : EmbeddedTorus R z) :
    closure (core R z) =ᵐ[volume] core R z := by
  have null := graph_range_null (i.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num))
  have ct := i.periodicTorus.isCompact_range_torusMap
  have ev : ∀ᵐ x ∂volume, x ∉ range (torusMap R z) := ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using null)
  filter_upwards [ev] with x ht
  refine ⟨fun hx => ?_, fun hx => subset_closure hx⟩
  by_contra no
  have dis : Disjoint {x} (range (torusMap R z)) := Set.disjoint_singleton_left.mpr ht
  exact Set.disjoint_left.mp (outside_core ct.isClosed (isPathConnected_singleton x)
    dis (mem_singleton x) no) (mem_singleton x) hx

theorem shell_div {R z S w : ℝ → ℝ → ℝ} {U : Set Space} {Y : Space → Space}
    (i : EmbeddedTorus R z) (o : EmbeddedTorus S w)
    (oi : IsOpen (core R z)) (oo : IsOpen (core S w))
    (ci : IsCompact (closure (core R z))) (co : IsCompact (closure (core S w)))
    (nest : closure (core R z) ⊆ core S w)
    (ri : range (torusMap R z) ⊆ closure (core S w) \ core R z)
    (ro : range (torusMap S w) ⊆ closure (core S w) \ core R z)
    (op : IsOpen U) (sub : closure (core S w) \ core R z ⊆ U)
    (sm : ContDiffOn ℝ 1 Y U) (zero : ∀ x ∈ U, fieldDiv Y x = 0)
    (ti : TangentTrace R z Y) (to' : TangentTrace S w Y) :
    ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      (∫ y in closure (core S w) \ core R z, fderiv ℝ ψ y (Y y)) = 0 := by
  intro ψ reg supp
  have ck : IsClosed (closure (core S w) \ core R z) := co.isClosed.inter oi.isClosed_compl
  obtain ⟨W,c,k,e⟩ := localize op ck sm zero reg supp (inter_subset_right.trans sub)
  have tan {A b : ℝ → ℝ → ℝ} (t : TangentTrace A b Y)
      (m : range (torusMap A b) ⊆ closure (core S w) \ core R z) : TangentTrace A b W := by
    intro q
    obtain ⟨v,h⟩ := t q
    exact ⟨ψ (torusMap A b q) • v,by rw [map_smul,h,(e _ (m (mem_range_self q))).1]⟩
  have int : IntegrableOn (fieldDiv W) (closure (core S w)) := (QSRank.continuous_fieldDiv c).continuousOn.integrableOn_compact co
  have eq : EqOn (fun x => fderiv ℝ ψ x (Y x)) (fieldDiv W) (closure (core S w) \ core R z) :=
    fun x h => (e x h).2.symm
  rw [setIntegral_congr_fun ck.measurableSet eq,
    setIntegral_sdiff oi.measurableSet int (subset_closure.trans (nest.trans subset_closure)),
    setIntegral_congr_set (core_closure_ae o),core_div o oo co c k (tan to' ro),
    core_div i oi ci c k (tan ti ri),sub_zero]

end PlasmaLean.Circular.Construction.Flow.Persist
