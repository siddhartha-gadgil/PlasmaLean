/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyVacuum

/-! # Finite speed for a current with fixed spatial support -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
open Fields MeasureTheory Set Filter Topology

open Metric Real MaxwellGroup

variable {A : Set Space} {u : State} {T : ℝ} {g : ℝ → State}

/-- The current is confined to a fixed set, which need not be compact. -/
theorem static_support
    (st : ∀ a r, Disjoint (closedBall a r) A → Stationary u a r)
    (src : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∀ᵐ x, x ∉ A → g s x = 0)
    (i : Integrable g) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x, x ∉ cthickening t A → forced u g t x = u x := by
  apply ae_local (U := (cthickening t A)ᶜ)
  intro x hx
  obtain ⟨r,h,d⟩ := clearance hx
  obtain ⟨l,p,q⟩ := exists_between h
  have e := st x l (d.mono_left (closedBall_subset_ball q))
  have b := e.source le_rfl ht.1 i.intervalIntegrable
  have z : (∫ s in (0:ℝ)..t, ‖localization x (l-s) (g s)‖) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) src,
      ae_restrict_mem measurableSet_Ioc] with s k a
    rw [Pi.zero_apply,norm_eq_zero,← sub_zero (g s)]
    apply local_eq
    filter_upwards [k,Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with y v f m
    rw [f,Pi.zero_apply]
    apply v
    intro c
    exact disjoint_left.mp d (ball_subset_ball (by linarith [a.1] : l-s ≤ r) m) c
  rw [z] at b
  have c : localize x (l-t) (forced u g t - u) = 0 := norm_le_zero_iff.mp b
  refine ⟨l-t,sub_pos.mpr p,?_⟩
  filter_upwards [ae_restrict_of_ae (localized x (l-t) (forced u g t - u)),
    ae_restrict_of_ae (Lp.coeFn_sub (forced u g t) u),
    ae_restrict_of_ae (Lp.coeFn_zero Fiber 2 (volume : Measure Space)),
    ae_restrict_mem measurableSet_ball] with y h a v m
  rw [c,v,Pi.zero_apply,indicator_of_mem m,a,Pi.sub_apply,eq_comm,sub_eq_zero] at h
  exact h

end PlasmaLean.Circular.Construction.Flow.Persist.WaveZone
