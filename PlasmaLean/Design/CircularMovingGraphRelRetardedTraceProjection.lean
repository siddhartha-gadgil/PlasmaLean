/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceResidual

/-! # Local source bounds for the spatial cone law -/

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

theorem projection_bound (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ)
    (hw : ∀ i, ContDiff ℝ 1 (w i)) (kw : ∀ i, HasCompactSupport (w i))
    (A B C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {D H : Flight.Field} {Y Z : ℝ → Total}
      {U G : Base → ℝ} {F : Base → Space} {t : ℝ} {x : Space},
      Project m q D H w Y Z U F G t x →
      ‖D.val t x‖ ≤ A → ‖H.val t x‖ ≤ A →
      (∀ᵐ z ∂Species.μ, z.2 ∈ tsupport (w z.1) →
        |slice (Y t) x z| ≤ B ∧ |slice (Z t) x z| ≤ C) →
      |U (x,t)| ≤ L ∧ |G (x,t)| ≤ L := by
  let K := ⋃ i, (fun y : Space => (i,y)) '' tsupport (w i)
  have cp : IsCompact K := isCompact_iUnion fun i =>
    (kw i).isCompact.image (continuous_const.prodMk continuous_id)
  obtain ⟨_,W,d⟩ := weight_bounded hw kw
  obtain ⟨J,pj,j⟩ := uniform_kick pm q A hw kw
  let R := |B| * |W|+(|C| * |W|+|B| * J)
  let g := K.indicator (fun _ => R)
  have i : Integrable g Species.μ :=
    (integrableOn_const cp.measure_lt_top.ne).integrable_indicator cp.measurableSet
  have pr : 0 ≤ R := by unfold R; positivity
  refine ⟨∫ z, g z ∂Species.μ,integral_nonneg (indicator_nonneg fun _ _ => pr),?_⟩
  intro D H Y Z U G F t x r ed eh bd
  have l : ∀ᵐ z ∂Species.μ, ‖slice (Y t) x z * mass w z‖ ≤ g z ∧
      ‖defect m q D H w (slice (Y t) x) (slice (Z t) x) t x z‖ ≤ g z := by
    filter_upwards [bd] with z hz
    by_cases e : z.2 ∈ tsupport (w z.1)
    · have mem : z ∈ K := mem_iUnion.mpr ⟨z.1,z.2,e,rfl⟩
      rw [show g z = R from indicator_of_mem mem _]
      obtain ⟨l1,l2⟩ := hz e
      have u : ‖slice (Y t) x z‖ ≤ |B| := l1.trans (le_abs_self _)
      have v : ‖slice (Z t) x z‖ ≤ |C| := l2.trans (le_abs_self _)
      have a := (d z).trans (le_abs_self _)
      simp only [defect,norm_mul]
      refine ⟨(mul_le_mul u a (norm_nonneg _) (abs_nonneg _)).trans
        (le_add_of_nonneg_right (by positivity)),?_⟩
      refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans
        (le_add_of_nonneg_left (by positivity : 0 ≤ |B| * |W|)))
      · rw [norm_mul]
        exact mul_le_mul v a (norm_nonneg _) (abs_nonneg _)
      rw [norm_mul]
      exact mul_le_mul u (j D H t x ed eh z) (norm_nonneg _) (abs_nonneg _)
    have a : mass w z = 0 := notMem_tsupport_iff_eventuallyEq.mp e |>.eq_of_nhds
    have b : kick m q D H w t (x,z) = 0 := by simp [kick,fderiv_of_notMem_tsupport ℝ e]
    have pg : 0 ≤ g z := indicator_nonneg (fun _ _ => pr) z
    simp only [defect,a,b,mul_zero,add_zero,norm_zero,and_self]
    exact pg
  rw [r.value,r.cost,← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact ⟨norm_integral_le_of_norm_le i (l.mono fun _ h => h.1),
    norm_integral_le_of_norm_le i (l.mono fun _ h => h.2)⟩

end Spatial
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
