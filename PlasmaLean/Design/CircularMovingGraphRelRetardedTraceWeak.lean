/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceProject

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace Spatial
open Average (V)
variable {φ ψ a : Base → ℝ} {b : Base → Grad} {x : Space} {T : ℝ}
  {w : Fin 6 → Space → ℝ} {m q : Fin 6 → ℝ} {D H : Flight.Field}
  {Y Z : ℝ → Total} {U G : Base → ℝ} {F : Base → Space}

structure Localized (m q : Fin 6 → ℝ) (D H : Flight.Field) (Y Z : ℝ → Total)
    (T : ℝ) (w : Fin 6 → Space → ℝ) : Prop where
  positive : 0 ≤ T
  mass : Continuous Y
  source : Continuous Z
  smooth : ∀ i, ContDiff ℝ 1 (w i)
  supp : ∀ i, HasCompactSupport (w i)
  inequality : ∀ ψ : Base → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    (∀ y s, s ∈ Icc 0 T → 0 ≤ ψ (y,s)) →
    moment (tensor ψ w) T (Y T) ≤ moment (tensor ψ w) 0 (Y 0) +
      (∫ s in (0:ℝ)..T, moment (tensor ψ w) s (Z s)) +
      ∫ s in (0:ℝ)..T, moment (stream m q D H (tensor ψ w)) s (Y s)

theorem initial_eval {Y₀ : Total} (r : Test (tensor ψ w))
    (e : ∀ y s, s ∈ Icc 0 T → ψ (y,s) = φ (y,s))
    (z : ∀ y s, s ∈ Icc 0 T → T ≤ ‖y-x‖ → φ (y,s) = 0)
    (p : 0 ≤ T) :
    moment (tensor ψ w) 0 Y₀ =
      ∫ y in closedBall x T, density w (slice Y₀ y) * φ (y,0) := by
  rw [moment,integral_prod _ (r.weighted 0 Y₀),
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro y hy
      rw [z _ _ (left_mem_Icc.mpr p) (lt_of_not_ge (mt mem_closedBall_iff_norm.mpr hy)).le,mul_zero])]
  apply integral_congr_ae
  filter_upwards with y
  rw [density,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  simp only [eval,tensor,e y 0 (left_mem_Icc.mpr p),mass,slice]
  ring

theorem project_pair {t : ℝ} (ht : t ∈ Ioo 0 T)
    (g : ∀ᵐ y, Project m q D H w Y Z U F G t y)
    (r : Partials φ a b) (e : ∀ y s, s ∈ Icc 0 T → ψ (y,s) = φ (y,s))
    (z : ∀ y s, s ∈ Icc 0 T → T ≤ ‖y-x‖ → φ (y,s) = 0)
    (j : ∀ i, ContDiff ℝ 1 (w i))
    (v : Test (tensor ψ w)) (u : Test (stream m q D H (tensor ψ w))) :
    moment (tensor ψ w) t (Z t) + moment (stream m q D H (tensor ψ w)) t (Y t) =
      ∫ y in closedBall x T, G (y,t)*φ (y,t) + (U (y,t)*a (y,t) + b (y,t) (F (y,t))) := by
  have i := v.weighted t (Z t)
  have l := u.weighted t (Y t)
  unfold moment
  erw [← integral_add i l,integral_prod _ (i.add l),
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro y hy
      obtain ⟨a₁,a₂,a₃⟩ := r.off z ht hy
      simp [a₁,a₂,a₃])]
  apply integral_congr_ae
  filter_upwards [g] with y hy
  exact hy.pair r e j ht

theorem cyl_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : Base → E} {g : Base → E →L[ℝ] ℝ}
    (i : Integrable y (Lateral.cylinder x T)) (c : Continuous g) :
    Integrable (fun q => g q (y q)) (Lateral.cylinder x T) := by
  obtain ⟨C,h⟩ := ((isCompact_closedBall x T).prod (isCompact_Icc (a:=(0:ℝ)) (b:=T))).exists_bound_of_continuousOn c.continuousOn
  refine (i.norm.const_mul C).mono' ((show Continuous (fun z : (E →L[ℝ] ℝ) × E => z.1 z.2) by fun_prop).comp_aestronglyMeasurable
    (c.aestronglyMeasurable.prodMk i.aestronglyMeasurable)) ?_
  unfold Lateral.cylinder
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_closedBall.prod measurableSet_Ioc)] with q hq
  exact (g q).le_of_opNorm_le (h q ⟨hq.1,Ioc_subset_Icc_self hq.2⟩) _

end Spatial

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
