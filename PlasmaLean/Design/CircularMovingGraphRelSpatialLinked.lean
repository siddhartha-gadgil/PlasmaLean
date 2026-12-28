/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPair

/-! # Realization of the angular and unrestricted source terms on physical time slices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
/-- A simultaneous time representative with the actual weak traces. -/
def Slices (b : Calibrated) (P : Parameters) (m q : Fin 6 → ℝ)
    (rate : Fin 6 → ℝ → ℝ) (L : ℝ) (g : Fin 6 → Spacetime → Space → ℝ)
    (G : Total) (U : MaxwellGroup.State) (H : Space → Space)
    (J : ℝ → MaxwellGroup.State) (w : ℝ → Space → Cell) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 10, ∀ φ, Test φ → (∀ j, ContDiff ℝ 2 (φ j)) →
    (∫ x, integralTest (cellTest φ (WithLp.toLp 2 (t,x))) (w t x)) =
      kineticRHS b P m q rate t L g G U H J φ

/-- Identification of phase density, signed source, Lorentz force and
angular generator. Velocities here use the normalized light speed one. -/
structure Linked (u : Slot) (i : Fin 6) (W : Set Space) (b : Calibrated) (P : Parameters)
    (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (U : MaxwellGroup.State) (H : Space → Space)
    (J : ℝ → MaxwellGroup.State) (w : ℝ → Space → Cell) : Prop where
  density : ∀ t x, Matches u.R i (w t x) (u.f t x)
  phase : ∀ᵐ z ∂Column.strip 10, w z.1 z.2 = Transport.stateAt L g z.1 z.2
  source : ∀ t x, Matches u.R i (rawLaw b P (w t x)) (u.S t x)
  field : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), ∀ᵐ x, x ∈ W → ∀ p,
    let Y := forced U (fun s => -J s) t x
    u.A t x p = q i • (readE Y + cross (V (m i) p) (readB Y + H x))
  velocity : u.V = V (m i)
  angular : ∀ h p, u.Ω h p = rate i ‖p‖ * AngleTest.lap h p

namespace Linked

variable {u : Slot} {i : Fin 6} {W : Set Space} {b : Calibrated} {P : Parameters}
    {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ} {L t : ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {U : MaxwellGroup.State} {H : Space → Space}
    {J : ℝ → MaxwellGroup.State} {w : ℝ → Space → Cell}
    (e : Linked u i W b P m q rate L g U H J w) {a h : Space → ℝ}

include e

theorem spin_limit (ht : t ∈ Icc (0:ℝ) 10) (ca : ContDiff ℝ ∞ a)
    (ka : HasCompactSupport a) (ch : ContDiff ℝ ∞ h) :
    angularLimit t L g (select u.R i a h) rate =
    ∫ s in (0:ℝ)..t, ∫ x, pair u.R (u.scatter h) (scalar a) (s,x) := by
  have ca' : Continuous (scalar a) := ca.continuous.smul continuous_const
  have ka' : HasCompactSupport (scalar a) := ka.smul_right
  have b' := (select_test u.R i ca ka ch).1
  have off : ∀ s ∈ Ioo 0 t, ∀ x, WithLp.toLp 2 (s,x) ∉ region t (select u.R i a h) →
      cellLap (select u.R i a h) rate (WithLp.toLp 2 (s,x)) (Transport.stateAt L g s x) = 0 := by
    intro s hs x hx
    have v (j : Fin 6) : (fun p => cellTest (select u.R i a h) (WithLp.toLp 2 (s,x)) (j,p)) =
        fun _ => 0 := funext fun p => region_off hs hx _
    unfold cellLap
    simp only [v]
    simp [AngleTest.lap,AngleTest.curve,Function.comp_def]
  have m : Column.strip t ≤ Column.strip 10 :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) le_rfl
  rw [angularLimit,region_extend b' _ off,intervalIntegral.integral_of_le ht.1,
    ← integral_prod _ (pair_int (u.spin ch) ca' ka' t).2]
  apply integral_congr_ae
  filter_upwards [ae_mono m e.phase,Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := t)))] with z hz hzt
  have l := e.density z.1 z.2
  rw [hz] at l
  exact u.angular_one ⟨hzt.1.le,hzt.2.trans ht.2⟩ l (e.angular h)

theorem reaction (ht : t ∈ Icc (0:ℝ) 10) (a : Space → ℝ)
    (ch : ContDiff ℝ ∞ h) :
    (∫ s in (0:ℝ)..t, unrestricted b P L g (select u.R i a h) s) =
      ∫ s in (0:ℝ)..t, ∫ x, pair u.R (Cuts.part u.S h) (scalar a) (s,x) := by
  rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2)
    (Measure.ae_ae_of_ae_prod e.phase), ae_restrict_mem measurableSet_Ioc] with s hs hst
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  have l := e.source s x
  rw [show w s x = Transport.stateAt L g s x from hx] at l
  exact moment_one (a := a) ⟨hst.1.le,hst.2.trans ht.2⟩ x ((u.birth ch).slice s x) l

end Linked

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
