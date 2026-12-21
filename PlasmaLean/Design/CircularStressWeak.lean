/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressIntegral
public import PlasmaLean.Design.CircularStressTest

/-! # A distributional divergence formula for tangent jumps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Stress

open PhaseData

open scoped Classical
open Fields.QSRank

def WeakSolenoidal (U : Set Space) (W : Space → Space) :=
  ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    Integrable (fun x => fderiv ℝ ψ x (W x)) ∧ (∫ x, fderiv ℝ ψ x (W x)) = 0

theorem weak_jump {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z)
    (op : IsOpen (core R z)) (compact : IsCompact (closure (core R z)))
    {U V : Set Space} (ou : IsOpen U) (ov : IsOpen V)
    (cu : closure (core R z) ⊆ U) (su : range (torusMap R z) ⊆ U)
    (sv : range (torusMap R z) ⊆ V)
    {F G : Space → Space} (df : ContDiffOn ℝ 1 F U) (dg : ContDiffOn ℝ 1 G V)
    (zf : ∀ x ∈ U, fieldDiv F x = 0) (zg : ∀ x ∈ V, fieldDiv G x = 0)
    (jump : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y) - G (torusMap R z y)) :
    WeakSolenoidal (core R z ∪ V) ((core R z).piecewise F G) := by
  intro ψ test cp sub
  have closed := emb.periodicTorus.isCompact_range_torusMap.isClosed
  obtain ⟨A,ca,ka,ea⟩ := localize ou (isClosed_closure.union closed) df zf test cp
    (fun _ h => h.2.elim (fun m => cu m) (fun m => su m))
  obtain ⟨B,cb,kb,eb⟩ := localize ov (op.isClosed_compl.union closed) dg zg test cp
    (fun _ h => h.2.elim (fun m => (sub h.1).resolve_left m) (fun m => sv m))
  have tan (y) : ∃ v, fderiv ℝ (torusMap R z) y v = (A-B) (torusMap R z y) := by
    obtain ⟨v,hv⟩ := jump y
    refine ⟨ψ (torusMap R z y) • v,?_⟩
    rw [map_smul,hv,Pi.sub_apply,(ea _ (Or.inr (mem_range_self y))).1,
      (eb _ (Or.inr (mem_range_self y))).1,smul_sub]
  have eq : (fun x => fderiv ℝ ψ x ((core R z).piecewise F G x)) =
      fieldDiv B + (core R z).indicator (fieldDiv (A-B)) := by
    funext x
    rw [Pi.add_apply]
    by_cases hx : x ∈ core R z
    · rw [piecewise_eq_of_mem _ _ _ hx,indicator_of_mem hx,← (ea _ (Or.inl (subset_closure hx))).2,
        fieldDiv,fieldDiv,fieldDiv,fderiv_sub (ca.differentiable one_ne_zero x)
          (cb.differentiable one_ne_zero x),divOp_sub,add_sub_cancel]
    · rw [piecewise_eq_of_notMem _ _ _ hx,indicator_of_notMem hx,add_zero,(eb _ (Or.inl hx)).2]
  have int {W : Space → Space} (c : ContDiff ℝ 1 W) (k : HasCompactSupport W) :
      Integrable (fieldDiv W) :=
    integrable_fieldDiv c k.isCompact (fun _ h => image_eq_zero_of_notMem_tsupport h)
  have i := int cb kb
  have j := (int (ca.sub cb) (ka.sub kb)).indicator op.measurableSet
  rw [eq]
  refine ⟨i.add j,?_⟩
  refine (integral_add i j).trans ?_
  rw [integral_fieldDiv_eq_zero cb kb,integral_indicator op.measurableSet,
    core_div (W := fun x => A x - B x) emb op compact (ca.sub cb) (ka.sub kb) tan,zero_add]

end Stress

end PlasmaLean.Circular.Construction.Flow
