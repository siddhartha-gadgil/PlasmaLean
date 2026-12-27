/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCapTransportIncident

/-! # Incident field in a translated winding limit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Transport

open scoped RealInnerProductSpace

variable {b : Space} {r T : ℝ}

variable {D : ℕ → Field} {c : ℕ → Space} {H : Space → Space}
    {U : ℝ → MaxwellGroup.State} {W : ℕ → ℝ → MaxwellGroup.State}

variable {k : ℕ → MaxwellGroup.Kernel} {ε : ℕ → ℝ}

theorem Background.uniform {Y : Space}
    (g : ∀ R, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t x, ‖x‖ ≤ R →
      dist Y ((D n).val t (c n + x)) < ε)
    (b : Space) (r T : ℝ) : Background D c b r T (fun _ => Y) := by
  have j : IntegrableOn (fun _ : Space => Y) (ball b r) := integrableOn_const measure_ball_lt_top.ne
  have q (a : ℝ) (p : 0 < a) : ∀ᶠ n in atTop, ∀ t,
      (∫ x in ball b r, ‖Y - incident D c n t x‖) < a := by
    let v := volume.real (ball b r)
    have v₀ : 0 ≤ v := measureReal_nonneg
    let u := a/(v+1)
    have u₀ : 0 < u := by unfold u; positivity
    filter_upwards [g (r+‖b‖) u u₀] with n l t
    calc
      _ ≤ ∫ _ in ball b r, u := by
        apply integral_mono_ae (j.sub (incident_int D c b r n t)).norm
          (integrableOn_const measure_ball_lt_top.ne)
        filter_upwards [ae_restrict_mem measurableSet_ball] with x h
        rw [mem_ball,dist_eq_norm] at h
        exact (dist_eq_norm _ _).symm.le.trans (l t x
          ((norm_le_norm_sub_add x b).trans (add_le_add h.le le_rfl))).le
      _ < a := by
        rw [setIntegral_const,smul_eq_mul]
        change v * (a/(v+1)) < a
        rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
        nlinarith
  refine of_error measurable_const j (fun t _ => ?_) ((q 1 one_pos).mono fun n h t _ => (h t).le)
  refine Metric.tendsto_nhds.mpr fun a p => ?_
  filter_upwards [q a p] with n l
  rw [dist_zero_right,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact l t

open GraphMetric GraphMetric.PlanarCap CoilControl

theorem Background.translated {Λ : ℕ → ℝ} {y : Space}
    (m : MemLp H 2 volume) (p : Tendsto Λ atTop atTop)
    (a : Tendsto (reference Λ c) atTop (𝓝 y)) (cont : ContinuousAt H y)
    (unit : ∀ n, (k n).UnitAt (ε n)) (thin : Tendsto ε atTop (𝓝 0))
    (bg : ∀ n t x, (D n).val t x = ∫ b, (k n).f (x-b) • (H ∘ Dilation.back (Λ n)) b)
    (b : Space) (r T : ℝ) : Background D c b r T (fun _ => H y) :=
  uniform (incident_limit m p a cont unit
    ((thin.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le) bg) b r T

end Transport

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
