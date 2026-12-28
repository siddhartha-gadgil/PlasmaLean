/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailCone

/-! # Removing the center-dependent exceptional times -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tail


variable {τ η : ℝ} {K : Space → ℝ} {f : ℝ → Total}

theorem scan_cont (ck : Continuous K) (hk : HasCompactSupport K)
    (cf : Continuous f) (A : ℝ) : Continuous (scan A f K) := by
  let F := fun z : ℝ × Ray => ∫ s in (0:ℝ)..z.1, probe A (f s) K ((z.1-s) • (z.2:Space))
  have c : Continuous F := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun z : ℝ × Ray => fun s => probe A (f s) K ((z.1-s) • (z.2:Space))) ?_
      continuous_fst
    exact (probe_cont ck hk A).comp
      (show Continuous (fun q : (ℝ × Ray) × ℝ =>
        (f q.2,(q.1.1-q.2) • (q.1.2:Space))) by fun_prop)
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨B,b⟩ := ((isCompact_closedBall t 1).prod (isCompact_univ (X:=Ray))).exists_bound_of_continuousOn c.continuousOn
  refine continuousAt_of_dominated (μ:=sphereLaw) (F:=fun x w => F (x,w))
    ?_ ?_ (integrable_const B) ?_
  · exact Eventually.of_forall fun _ => (c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds t zero_lt_one] with x hx
    exact ae_of_all _ fun w => b (x,w) ⟨hx,mem_univ _⟩
  exact ae_of_all _ fun _ => (c.comp (continuous_id.prodMk continuous_const)).continuousAt

theorem scan_every (ck : Continuous K) (hk : HasCompactSupport K)
    (cf : Continuous f) (A : ℝ) (pt : 0 < τ)
    (s : ∀ᵐ t ∂volume.restrict (Icc 0 τ), scan A f K t ≤ η) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    scan A f K t ≤ η := by
  have c := scan_cont ck hk cf A
  have j : (fun x => min (scan A f K x) η) =ᵐ[volume.restrict (Icc 0 τ)] scan A f K :=
    s.mono fun _ h => min_eq_left h
  exact (Measure.eqOn_of_ae_eq j (c.min continuous_const).continuousOn
    c.continuousOn (by rw [interior_Icc,closure_Ioo pt.ne]) ht).symm.trans_le (min_le_right _ _)

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
