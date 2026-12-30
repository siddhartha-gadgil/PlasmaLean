/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeans

/-! # Temperature, current and stress along a translated sequence -/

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

open Mollifier
variable {τ β : ℝ} {v : Device τ β} {u : Traces v} (J : Gaps u)
    {M : ℝ} {w Λ : ℕ → ℝ} {b : ℕ → Space}

variable {J} {m : Means}

theorem means_translate (pw : ∀ n, 0 < w n) (large : Tendsto w atTop atTop)
    (h : Tendsto (fun n => means J (w n) (Λ n) (b n)) atTop (𝓝 m)) (x : Space) :
    Tendsto (fun n => means J (w n) (Λ n) (b n + x)) atTop (𝓝 m) := by
  obtain ⟨M,_,e⟩ := bounded J
  have c (n : ℕ) : Measurable (fun y : Space => (Λ n)⁻¹ • y) := by fun_prop
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_))
  · exact fraction_translate (O:=fun n => expand (Λ n) (outsideRegion v)) pw large
      (fun n => v.v.dom.oo.measurableSet.preimage (c n)) h.fst_nhds x
  · exact fraction_translate (O:=fun n => expand (Λ n) (inside v)) pw large
      (fun n => v.v.dom.oi.measurableSet.preimage (c n)) h.snd_nhds.fst_nhds x
  · exact scalar_translate pw large (fun n => (e (Λ n)).1) h.snd_nhds.snd_nhds.fst_nhds x
  exact scalar_translate pw large (fun n => (e (Λ n)).2) h.snd_nhds.snd_nhds.snd_nhds x

theorem blend_limit (h : Tendsto (fun n => means J (w n) (Λ n) (b n)) atTop (𝓝 m)) :
    Tendsto (fun n => blend (means J (w n) (Λ n) (b n))) atTop (𝓝 (blend m)) :=
  (show Continuous blend by unfold blend; fun_prop).continuousAt.tendsto.comp h

theorem means_range (pw : ∀ n, 0 < w n)
    (h : Tendsto (fun n => means J (w n) (Λ n) (b n)) atTop (𝓝 m)) :
    m.1 ∈ Icc (0:ℝ) 1 ∧ 0 ≤ blend m := by
  obtain ⟨_,_,p⟩ := pressure_bounds J
  exact ⟨isClosed_Icc.mem_of_tendsto h.fst_nhds
    (Eventually.of_forall fun n => Mollifier.range (pw n) _ _),
    ge_of_tendsto (blend_limit h) (Eventually.of_forall fun n => (p (pw n) _ _).1)⟩

theorem current_limit (u : Traces v) (pw : ∀ n, 0 < w n) (pl : ∀ n, 0 < Λ n)
    (large : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0)) (b : ℕ → Space) :
    Tendsto (fun n => fieldCurl (Traces.physical v (w n) (Λ n)) (b n)) atTop (𝓝 0) := by
  obtain ⟨η,C,p,k⟩ := curl_uniform u
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ ((tendsto_const_nhds (x:=C)).div_atTop large)
  filter_upwards [thin.eventually (gt_mem_nhds p)] with n j
  exact k (pw n) (pl n) j.le _

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
