/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialObserved

/-! # Bounded slices in normalized and SI units -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
variable {W : Set Space} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {K L M R N D ε : ℝ}
    {b : Calibrated} {P : Parameters} {rate : Fin 6 → ℝ → ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {G : Total} {w : ℝ → Space → Cell}
    (d : Observed W U H J K) (f : Profiles b P w M N D)
    (pd : 0 < D) (sg : Singular D rate)
    (r : Every.Traces b P masses (charges (chargeUnit ε)) rate 10 L R M g G U H J w)

/-- Simultaneous value bound in the normalized equation. -/
def ceiling (M N K e : ℝ) (i : Fin 6) := max 0 (max M (max N (‖charges e i‖ * (K+K))))

def normalized (e : ℝ) (i : Fin 6) : Slot where
  R := D
  pos := pd
  M := ceiling M N K e i
  nonneg := le_max_left _ _
  f := f.f i
  S := f.Q i
  A := d.force e i
  V := V (masses i)
  Ω := fun h p => rate i ‖p‖ * AngleTest.lap h p
  velocity := Average.V_smooth (masses_pos i)
  density := f.meas_f i
  source := f.meas_Q i
  acceleration := d.force_meas e i
  bd := by
    intro t x
    filter_upwards [f.bounds i t x] with p hp
    exact ⟨⟨hp.1.1,hp.1.2.trans (le_max_of_le_right (le_max_left _ _))⟩,
      hp.2.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      (d.force_bound e i t x p).trans
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
  angular := angular_bound sg i
  law := fun _ _ => empty_law _ _ _ _

include r in
theorem linked (i : Fin 6) :
    Linked (normalized d f pd sg (chargeUnit ε) i) i (meterSet W) b P masses
      (charges (chargeUnit ε)) rate L g U H J w := by
  refine ⟨f.phase i,r.ae,f.source i,?_,rfl,fun _ _ => rfl⟩
  filter_upwards [d.eq] with t a
  filter_upwards [a] with x h hx p
  simp only [normalized,Observed.force,(h hx).1,(h hx).2]

namespace Slot

def si (u : Slot) (W : Set Space)
    (law : ∀ h, ContDiff ℝ ∞ h → Equation (meterSet W) u.R (Cuts.part u.f h)
      (Cuts.forcing u.f u.S u.A u.Ω h) (Cuts.transport u.f u.V h)) :
    Cuts.Capped W where
  R := u.R
  pos := u.pos
  M := 10^20 * u.M
  nonneg := mul_nonneg (by norm_num) u.nonneg
  f := restore (10^20) u.f
  S := restore (10^20) u.S
  A := restoreForce u.A
  V := restoreVelocity u.V
  Ω := u.Ω
  velocity := u.velocity.const_smul _
  density := (u.density.comp ((measurable_fst.fst.prodMk
    (back_meas.comp measurable_fst.snd)).prodMk measurable_snd)).const_smul (10^20 : ℝ)
  source := (u.source.comp ((measurable_fst.fst.prodMk
    (back_meas.comp measurable_fst.snd)).prodMk measurable_snd)).const_smul (10^20 : ℝ)
  acceleration := u.acceleration.comp ((measurable_fst.fst.prodMk
    (back_meas.comp measurable_fst.snd)).prodMk measurable_snd)
  bd := by
    intro t x
    filter_upwards [u.bd t (back x)] with p h
    simp only [restore,restoreForce,smul_eq_mul,norm_mul,Real.norm_of_nonneg
      (show 0 ≤ (10:ℝ)^20 by norm_num)]
    exact ⟨⟨mul_nonneg (by norm_num) h.1.1,
      mul_le_mul_of_nonneg_left h.1.2 (by norm_num)⟩,
      mul_le_mul_of_nonneg_left h.2.1 (by norm_num),
      h.2.2.trans (le_mul_of_one_le_left u.nonneg (by norm_num))⟩
  angular := u.angular
  law := fun h ch => restore_equation u ch (law h ch)

end Slot

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
