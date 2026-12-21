/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularContact

/-! # Upper contacts at every point via limits of tangent planes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}


variable {R : ℝ} {L : NNReal}

/-- A limiting differential from ordinary differentiability points. -/
def Reachable (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (P : ℝ × ℝ →L[ℝ] ℝ) : Prop :=
  ∃ x : ℕ → ℝ × ℝ, (∀ n, DifferentiableAt ℝ F (x n)) ∧
    Tendsto x atTop (𝓝 q) ∧ Tendsto (fun n => fderiv ℝ F (x n)) atTop (𝓝 P)

theorem reachable_exists (lf : LipschitzWith L F) (q : ℝ × ℝ) :
    ∃ P, Reachable F q P := by
  have dense : Dense {x | DifferentiableAt ℝ F x} :=
    Measure.dense_of_ae (μ := (volume.prod volume : Measure (ℝ × ℝ))) lf.ae_differentiableAt
  obtain ⟨x,dx,tx⟩ := mem_closure_iff_seq_limit.mp (dense q)
  have bd (n : ℕ) : fderiv ℝ F (x n) ∈ Metric.closedBall 0 (L:ℝ) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact norm_fderiv_le_of_lipschitz ℝ lf
  obtain ⟨P,_,φ,mono,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bd
  have t := tx.comp mono.tendsto_atTop
  exact ⟨P,x ∘ φ,fun _ => dx _,t,lim⟩

theorem Reachable.support {P : ℝ × ℝ →L[ℝ] ℝ} (r : Reachable F q P)
    (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R) (lf : LipschitzWith L F) :
    ∃ G, HasFDerivAt G (-P) q ∧ G q = -F q ∧ ∀ x, G x ≤ -F x := by
  obtain ⟨x,dx,t,lim⟩ := r
  let G := fun y => min (-F y) (-F q - P (y-q))
  refine ⟨G,?_,by simp [G],fun _ => min_le_left _ _⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε pe
  obtain ⟨δ,pδ,upper⟩ := h.uniform_upper pd pr pe
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ) pδ] with v hv
  have u : F (q+v)-F q-P v ≤ ε*‖v‖ := by
    have a := (lf.continuous.continuousAt.tendsto.comp (t.add_const v))
    have b := lf.continuous.continuousAt.tendsto.comp t
    have c := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto P).comp lim
    apply le_of_tendsto ((a.sub b).sub c)
    exact Eventually.of_forall fun n => upper (x n) (dx _) v
      (by simpa [Metric.mem_closedBall] using hv)
  simp only [G,add_sub_cancel_left,sub_self,map_zero,sub_zero,min_self,neg_apply,
    Real.norm_eq_abs,abs_le]
  have p := mul_nonneg pe.le (norm_nonneg v)
  rcases le_total (-F (q+v)) (-F q - P v) with l|l
  · rw [min_eq_left l]
    constructor <;> linarith
  rw [min_eq_right l]
  constructor <;> linarith

theorem SecondBound.upper_contact (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R)
    (lf : LipschitzWith L F) (q : ℝ × ℝ) : LowerContact (-F) q := by
  obtain ⟨P,r⟩ := reachable_exists lf q
  obtain ⟨G,d,e,b⟩ := r.support h pd pr lf
  exact ⟨G,d.differentiableAt,e,Eventually.of_forall b⟩

end PlasmaLean.Circular.Construction.Flow
