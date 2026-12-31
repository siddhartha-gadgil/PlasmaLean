/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallFiniteBudget
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFree
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltObserved

/-! # All-time field observations on the free evolution -/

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

namespace Free
variable (r : Free v pw pl e T p P P₀ R N Q L s rate f₀ T)

def path (n : ℕ) :=
  extend (r.run n).pos.le (prefixHistory (r.run n).le (r.run n).u)

theorem field_history {t : ℝ} (ht : t ∈ Ico 0 T) :
    Tendsto (fun n => r.path (r.z n) t) atTop
      (𝓝 (forced (field v pw pl) (fun s => -r.J s) t)) := by
  have bd (n) : P.A+(r.run n).time*N ≤ P.A+T*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right (r.run n).le (r.run n).source.safe.growth) _
  have j := r.sample.global_fields (src := fun n => (r.run n).source.prefix (r.run n).le)
    (M := fun _ => P.A) (N := fun _ => N) (R₀ := Λ * R)
    (δ := r.ε) (p := fun n => (r.run n).pos.le) (D := fun n => (r.run n).D)
    (x := fun _ => f₀) (Y := fun _ => field v pw pl)
    (u := fun n => prefixHistory (r.run n).le (r.run n).u)
    (fun n => (r.run n).pulse) r.whole.timeInt r.whole.current bd r.unit r.thin tendsto_const_nhds ht
  exact j.tendsto_at ⟨ht.1,le_rfl⟩

theorem pass_eventual_bound {B t : ℝ} (ht : t ∈ Ico 0 T)
    (b : ∀ᶠ n in atTop, ∀ s ∈ Icc 0 (r.run n).time, ∀ x, ‖(r.k n).observe (r.path n s) x‖ ≤ B) :
    ∀ᵐ x, ‖forced (field v pw pl) (fun s => -r.J s) t x‖ ≤ B := by
  have c := MaxwellGroup.Kernel.blend_tendsto (fun n => r.unit (r.z n))
    (r.thin.comp r.sample.mono.tendsto_atTop) (r.field_history ht)
  obtain ⟨m,j,g⟩ := (tendstoInMeasure_of_tendsto_Lp c).exists_seq_tendsto_ae
  have reach := j.tendsto_atTop.eventually
    (r.sample.mono.tendsto_atTop.eventually (r.sample.reach t ht.2))
  filter_upwards [g,ae_all_iff.mpr (fun n => (r.k n).blend_observe (r.path n t))] with x tx hx
  apply le_of_tendsto tx.norm
  filter_upwards [reach,j.tendsto_atTop.eventually (r.sample.mono.tendsto_atTop.eventually b)]
    with n hn bn
  exact (congrArg norm (hx (r.z (m n)))).trans_le (bn t ⟨ht.1,hn⟩ x)

end Free

/-- Rate-independent spacetime field bounds for each weak solution at this launch. -/
theorem FixedCommon.free_observed {rates : RateSet} {X : ℝ} {cut : (Fin 6 → ℝ) → ℝ}
    (prior : FixedCommon v pw pl e 10 (by norm_num) P P₀ R N Q L s rates C₀ X cut)
    (b : LaunchCap.Bounds v.v v.H C₀) (pos : ∀ α, rates α → 0 < cut α) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {α : Fin 6 → ℝ}, rates α →
      ∀ {f₀ : Total}
        (r : Free v pw pl e 10 (by norm_num) P P₀ R N Q L s (fun i t => α i/t^3) f₀ 10)
        (D : Set Space), ∃ d : Observed D (field v pw pl) (v.H ∘ Dilation.back Λ) r.J K,
          d.Every := by
  obtain ⟨Z,_,_,_,_,k⟩ := prior
  let B := |Z|
  have pb : 0 ≤ B := abs_nonneg _
  have pc := b.pos
  let K := max (‖readE‖ * B) (‖readB‖ * B + C₀)
  have pk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,pk,?_⟩
  intro α ha f₀ r D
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
    have h := (k α ha (r.unit n) (r.pos n) hn (r.run n)).2.1 t ht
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
