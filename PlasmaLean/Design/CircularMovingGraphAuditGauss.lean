/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditMeridian

/-! # Gauss identities for the two coherently oriented faces -/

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

namespace Meridian

open scoped Classical

variable {D : Set Space} {A : Space → Space} {i o : CurvedFace}
    {l μ p q σ η : ℝ} {U V Z : Set Space}

theorem test (cp : IsCompact D) (sub : D ⊆ domain) (ca : ContDiff ℝ 1 A)
    (closed : ∀ x ∈ D, fieldCurl A x = 0) :
    ∃ Y : Space → Space, ContDiff ℝ 1 Y ∧ (∀ x ∈ D, fieldDiv Y x = 0) ∧
      ∀ (f : CurvedFace) {s : ℝ}, Orientation f s → (∀ a b, 0 < f.R a b) →
      range f.toTestFace.map ⊆ D → ∀ φ,
        (∫ u, SmoothBoundary.flux f Y u ∂cellMeasure) =
        (2*π) * (s * Stress.meridional f.toTestFace.map A φ) := by
  obtain ⟨T,op,inc,c,h⟩ := longitude_closed
  let W := fun x => crossBilinear (A x) (longitudeField x)
  have reg : ContDiffOn ℝ 1 W T :=
    (crossBilinear.contDiff.comp_contDiffOn ca.contDiffOn).clm_apply c
  obtain ⟨Y,cy,_,eq⟩ := CurvedFace.cut_regular cp op (sub.trans inc) (by norm_num) reg
  refine ⟨Y,cy,?_,?_⟩
  · intro x hx
    rw [fieldDiv,(eq x hx).fderiv_eq]
    exact cross_div_zero (ca.differentiable one_ne_zero _)
      ((c.contDiffAt (op.mem_nhds (inc (sub hx)))).differentiableAt one_ne_zero)
      (closed x hx) (h x (inc (sub hx)))
  intro f s ori pos into φ
  refine Eq.trans (integral_congr_ae ?_)
    (flux_period ori pos ca (fun _ h => closed _ (into h)) φ)
  filter_upwards with u
  unfold SmoothBoundary.flux
  rw [(eq _ (into (mem_range_self u))).self_of_nhds]
  rfl

theorem core_zero (r : ReferenceStack i o l μ p q U V Z) (axis : circle 0 ∈ core i.R i.z)
    (oi : Orientation i σ) (ca : ContDiff ℝ 1 A)
    (closed : ∀ x ∈ closure (core i.R i.z), fieldCurl A x = 0) :
    Stress.ZeroPeriod i.toTestFace.map A := by
  have dom : closure (core i.R i.z) ⊆ domain :=
    fun x hx => tube_domain (r.thin x (subset_closure (r.nest hx))) (le_refl (infDist x mirrorAxis))
  obtain ⟨Y,cy,div,trace⟩ := test r.dom.ci dom ca closed
  have z : (∫ x in core i.R i.z, fieldDiv Y x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hx => div _ (subset_closure hx)
  have sub : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq r.oi]
    exact subset_union_right
  intro φ
  rw [core_gauss i r.oi axis r.dom.ci cy,neg_eq_zero,trace i oi r.pi sub φ] at z
  have ns : σ ≠ 0 := abs_pos.mp (by rw [oi.1]; exact one_pos)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left two_pi_pos.ne')).resolve_left ns

theorem boundary (r : ReferenceStack i o l μ p q U V Z) :
    range i.toTestFace.map ⊆ closure (core o.R o.z) \ core i.R i.z ∧
    range o.toTestFace.map ⊆ closure (core o.R o.z) \ core i.R i.z := by
  have a : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq r.oi]
    exact subset_union_right
  have b : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq r.oo]
    exact subset_union_right
  exact ⟨fun _ h => ⟨subset_closure (r.nest (a h)),fun t => pathComponentIn_subset t h⟩,
    fun _ h => ⟨b h,fun t => pathComponentIn_subset (r.nest (subset_closure t)) h⟩⟩

theorem shell_equal (r : ReferenceStack i o l μ p q U V Z)
    (axis : circle 0 ∈ core i.R i.z) (oi : Orientation i σ) (oo : Orientation o η)
    (ca : ContDiff ℝ 1 A) (closed : ∀ x ∈ closure (core o.R o.z) \ core i.R i.z,
      fieldCurl A x = 0) (φ ψ : ℝ) :
    σ * Stress.meridional i.toTestFace.map A φ =
      η * Stress.meridional o.toTestFace.map A ψ := by
  have dom : closure (core o.R o.z) \ core i.R i.z ⊆ domain :=
    fun x hx => tube_domain (r.thin x hx.1) (le_refl (infDist x mirrorAxis))
  obtain ⟨Y,cy,div,trace⟩ := test (r.dom.co.diff r.dom.oi) dom ca closed
  have z : (∫ x in core o.R o.z \ core i.R i.z, fieldDiv Y x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hx => div _ ⟨subset_closure hx.1,hx.2⟩
  rw [shell_gauss i o r.oi r.oo r.dom.ci r.dom.co axis r.nest cy,sub_eq_zero,
    trace i oi r.pi (boundary r).1 φ,trace o oo r.po (boundary r).2 ψ] at z
  exact mul_left_cancel₀ two_pi_pos.ne' z

end Meridian

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
