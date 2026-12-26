/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingMetricOperator

/-! # C¹ dependence in the uniform norm for compactly supported variations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open Filter Topology Metric
open scoped ContDiff

namespace GraphMetric

open BoundedContinuousFunction

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Set Space}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ E] in
private theorem family {F : X → Space → E} (cp : IsCompact L) {a : E}
    (fix : ∀ t x, x ∉ L → F t x = a) :
    ∃ A : X → BoundedContinuousFunction Space E, ∀ t, Continuous (F t) → ∀ x, A t x = F t x := by
  refine Classical.axiomOfChoice (r := fun t (a : BoundedContinuousFunction Space E) =>
    Continuous (F t) → ∀ x, a x = F t x) ?_
  intro t
  by_cases c : Continuous (F t)
  · obtain ⟨M,b⟩ := cp.exists_bound_of_continuousOn c.continuousOn
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ c (max M ‖a‖) ?_,fun _ _ => rfl⟩
    intro x
    by_cases hx : x ∈ L
    · exact (b x hx).trans (le_max_left _ _)
    rw [fix _ _ hx]
    exact le_max_right _ _
  exact ⟨0,fun h => (c h).elim⟩

private theorem lift_deriv (A : BoundedContinuousFunction Space (X →L[ℝ] E)) :
    ∃ T : X →L[ℝ] BoundedContinuousFunction Space E, ∀ v x, T v x = A x v := by
  let B := fun v : X => BoundedContinuousFunction.ofNormedAddCommGroup (fun x => A x v)
    (A.continuous.clm_apply continuous_const) (‖A‖ * ‖v‖)
    (fun x => (A x).le_of_opNorm_le (A.norm_coe_le_norm x) v)
  let J : X →ₗ[ℝ] BoundedContinuousFunction Space E :=
    { toFun := B
      map_add' := fun v w => BoundedContinuousFunction.ext fun x => (A x).map_add v w
      map_smul' := fun c v => BoundedContinuousFunction.ext fun x => (A x).map_smul c v }
  refine ⟨J.mkContinuous ‖A‖ ?_,fun _ _ => rfl⟩
  exact fun v => (BoundedContinuousFunction.norm_le (by positivity)).mpr
    (fun x => (A x).le_of_opNorm_le (A.norm_coe_le_norm x) v)

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
/-- Uniformity in the spatial argument follows from the tube lemma at a
single parameter value, with no local compactness assumption on parameters. -/
private theorem variation {J : X → Space → E} {t : X} (cp : IsCompact L)
    (z : ∀ u x, x ∉ L → J u x = 0)
    (c : ∀ x, ContinuousAt (Function.uncurry J) (t,x)) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ x, ‖J u x - J t x‖ ≤ ε := by
  let V := {p : X × Space | ‖J p.1 p.2 - J t p.2‖ < ε}
  have sub : ({t} : Set X) ×ˢ L ⊆ interior V := by
    rintro ⟨s,x⟩ ⟨he : s = t,_⟩
    subst s
    apply mem_interior_iff_mem_nhds.mpr
    have c' : ContinuousAt (fun p : X × Space => J t p.2) (t,x) :=
      by
        apply ContinuousAt.comp (g := Function.uncurry J) (f := fun p : X × Space => (t,p.2))
        · exact c x
        exact continuousAt_const.prodMk continuousAt_snd
    exact ((c x).sub c').norm (gt_mem_nhds (by simpa using pe))
  obtain ⟨U,W,op,_,ht,hl,inc⟩ := generalized_tube_lemma isCompact_singleton cp isOpen_interior sub
  filter_upwards [op.mem_nhds (ht (mem_singleton _))] with u hu
  intro x
  by_cases hx : x ∈ L
  · exact (show ‖J u x - J t x‖ < ε from interior_subset (inc
      (show (u,x) ∈ U ×ˢ W from ⟨hu,hl hx⟩))).le
  simp [z _ x hx,pe.le]

/-- A jointly C¹ coefficient family which is fixed off a compact set varies
C¹ in the supremum norm locally in its Banach parameter. -/
theorem sup_regular (F : X → Space → E) (cp : IsCompact L) {a : E}
    (fix : ∀ t x, x ∉ L → F t x = a)
    (sm : ∀ᶠ t in 𝓝 (0:X), ∀ x, ContDiffAt ℝ 1 (Function.uncurry F) (t,x)) :
    ∃ A : X → BoundedContinuousFunction Space E, ContDiffAt ℝ 1 A 0 ∧
      ∀ᶠ t in 𝓝 (0:X), ∀ x, A t x = F t x := by
  let J := fun t x => fderiv ℝ (fun u => F u x) t
  have z (u x) (hx : x ∉ L) : J u x = 0 := by simp [J,fix _ x hx]
  obtain ⟨W,hW,op,hw⟩ := _root_.mem_nhds_iff.mp sm
  have c (t) (ht : t ∈ W) : Continuous (F t) := continuous_iff_continuousAt.mpr
    fun x => (hW ht x).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have cj (t) (ht : t ∈ W) (x) : ContinuousAt (Function.uncurry J) (t,x) := by
    have cf : ContDiffAt ℝ 1 (Function.uncurry (fun p : X × Space => fun u => F u p.2))
        ((t,x),t) := by
      apply ContDiffAt.comp (g := Function.uncurry F) (f := fun p : (X × Space) × X => (p.2,p.1.2))
      · exact hW ht x
      exact contDiffAt_snd.prodMk contDiffAt_fst.snd
    exact (cf.fderiv (m := 0) contDiffAt_fst (by simp)).continuousAt
  have jc (t) (ht : t ∈ W) : Continuous (J t) := continuous_iff_continuousAt.mpr
    fun x => (cj t ht x).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨A,ea⟩ := family cp fix
  obtain ⟨B,eb⟩ := family cp z
  choose T et using fun t => lift_deriv (B t)
  have eq (t) (ht : t ∈ W) (v x) : T t v x = J t x v := by rw [et,eb t (jc t ht)]
  refine ⟨A,contDiffAt_one_iff.mpr ⟨T,W,op.mem_nhds hw,?_,?_⟩,?_⟩
  · intro t ht
    apply ContinuousAt.continuousWithinAt
    apply Metric.tendsto_nhds.mpr
    intro ε pe
    filter_upwards [variation cp z (cj t ht) (half_pos pe),op.mem_nhds ht] with u h hu
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self pe)
    apply ContinuousLinearMap.opNorm_le_bound _ (half_pos pe).le
    intro v
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖T u v x - T t v x‖ ≤ _
    rw [eq u hu,eq t ht]
    exact (J u x - J t x).le_of_opNorm_le (h x) v
  · intro t ht
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε pe
    obtain ⟨δ,pδ,b⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds ht)
      (variation cp z (cj t ht) pe))
    filter_upwards [ball_mem_nhds t pδ] with u hu
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖A u x - A t x - T t (u-t) x‖ ≤ _
    rw [ea u (c u (b hu).1),ea t (c t ht),eq t ht]
    refine (convex_ball t δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun s => F s x) (f' := fun s => J s x) ?_ (fun s hs => (b hs).2 x)
      (mem_ball_self pδ) hu
    intro s hs
    have d : DifferentiableAt ℝ (fun u => F u x) s := by
      apply DifferentiableAt.comp (g := Function.uncurry F) (f := fun u : X => (u,x))
      · exact (hW (b hs).1 x).differentiableAt one_ne_zero
      exact differentiableAt_id.prodMk (differentiableAt_const x)
    exact d.hasFDerivAt.hasFDerivWithinAt
  · filter_upwards [op.mem_nhds hw] with t ht using ea t (c t ht)

end GraphMetric
end PlasmaLean.Circular.Construction.Flow.Persist
