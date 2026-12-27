/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWaveZoneMollifier
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothPointwise

/-! # Identification of a weak limit away from the initial interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup


variable {k : MaxwellGroup.Kernel} {h r : ℝ} {a : Space}

namespace Mollifier

theorem inside (m : Mollifier k h) {x y : Space} (b : y ∈ ball a r)
    (n : k.f (y-x) ≠ 0) : x ∈ ball a (r+h) := by
  rw [mem_ball',dist_comm a x]
  have c : dist x y ≤ h := by rw [dist_comm,dist_eq_norm]; exact m.support _ n
  rw [add_comm]
  exact (dist_triangle x y a).trans_lt (add_lt_add_of_le_of_lt c (mem_ball.mp b))

theorem restrict_eq (m : Mollifier k h) {y : Space} (b : y ∈ ball a r)
    (u : State) :
    k.observe u y = k.observe (localization a (r+h) u) y := by
  unfold Kernel.observe
  apply integral_congr_ae
  filter_upwards [localized a (r+h) u] with x e
  by_cases d : k.f (y-x) = 0
  · rw [d,zero_smul,zero_smul]
  rw [indicator_of_mem (m.inside b d)] at e
  rw [show localization a (r+h) u x = u x from e]

theorem observe (m : Mollifier k h) (a : Space) (r : ℝ) (u : State) :
    (∫ y in ball a r, ‖k.observe u y‖^2) ≤ ‖localization a (r+h) u‖^2 := by
  let v := localization a (r+h) u
  have e : (∫ y in ball a r, ‖k.observe u y‖^2) =
      ∫ y in ball a r, ‖k.observe v y‖^2 := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y b
    change ‖k.observe u y‖^2 = ‖k.observe v y‖^2
    rw [m.restrict_eq b]
  rw [e]
  refine (setIntegral_le_integral (m.obs_int v) (ae_of_all _ fun _ => sq_nonneg _)).trans
    ((m.total v).trans_eq ?_)
  change _ = ‖v‖^2
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,← integral_re (L2.integrable_inner v v)]
  simp only [inner_self_eq_norm_sq]

theorem source (m : Mollifier k h) (a : Space) (r : ℝ)
    {u : State} {J : Current} (q : ∀ᵐ x, J x = u x) :
    ‖localization a r (k.source J)‖ ≤ ‖localization a (r+h) u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine le_trans (le_of_eq ?_) (m.observe a r u)
  rw [local_norm,ballEnergy]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (k.source_ae J)] with y hy
  rw [hy,Kernel.observe]
  congr 2
  exact integral_congr_ae (q.mono fun x e => congrArg (k.f (y-x) • ·) e)

end Mollifier

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
