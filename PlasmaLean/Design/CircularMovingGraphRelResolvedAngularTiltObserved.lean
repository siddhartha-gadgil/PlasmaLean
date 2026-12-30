/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedObserved
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformBudget

/-! # Bounded electromagnetic representatives uniform in an angular box -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial
variable {R P₀ N Q C₀ : ℝ} {P : Parameters} {s : Sensors}
    {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T} {f₀ : Total}


theorem Common.observed {rates : RateSet} {X : ℝ} {cut : (Fin 6 → ℝ) → ℝ}
    (prior : Common v e 10 (by norm_num) P P₀ R N Q L s rates C₀ X cut)
    (b : LaunchCap.Bounds v.v v.H C₀) (pos : ∀ α, rates α → 0 < cut α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Λ : ℝ in atTop,
      ∀ {α : Fin 6 → ℝ}, rates α →
      ∀ {w : ℝ} {pw : 0 < w} {pl : 0 < Λ} {f₀ : Total}
        (r : Solution v pw pl e 10 (by norm_num) P P₀ R N Q L s (fun i t => α i/t^3) f₀ 10)
        (D : Set Space), ∃ d : Observed D (field v pw pl) (v.H ∘ Dilation.back Λ) r.J K,
          d.Every := by
  obtain ⟨Z,_,_,_,_,k⟩ := prior
  let B := |Z|
  have pb : 0 ≤ B := abs_nonneg _
  have pc := b.pos
  let K := max (‖readE‖ * B) (‖readB‖ * B + C₀)
  have pk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,pk,?_⟩
  filter_upwards [k] with Λ z α ha w pw pl f₀ r D
  apply Observed.of_bound (v.field_continuous.measurable.comp
    (show Measurable (Dilation.back Λ) by unfold Dilation.back; fun_prop)) pk r.whole.continuous
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have m : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (r.run n).time, ∀ y : Space,
      ‖(r.k n).observe (r.path n t) y‖ ≤ B := by
    filter_upwards [r.thin.eventually (ge_mem_nhds (pos α ha))] with n hn t ht y
    have a := Pulse.Discrepancy.observe_pair (r.k n) (r.run n).pos.le
      (prefixHistory (r.run n).le (r.run n).u) (r.run n).D
      (r.run n).pulse.evolution.field.real (b.background (r.unit n) (r.run n).background) t y
    have h := (z α ha (r.unit n) (r.pos n) hn (r.run n)).2.1 t ht
    exact (norm_fst_le _).trans (a.trans (h.trans (le_abs_self _)))
  filter_upwards [r.pass_eventual_bound (Ioo_subset_Ico_self ht) m] with x hx _
  exact ⟨le_max_of_le_left ((readE.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg _))),
    le_max_of_le_right ((norm_add_le _ _).trans
      (add_le_add ((readB.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (b.incident _)))⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
