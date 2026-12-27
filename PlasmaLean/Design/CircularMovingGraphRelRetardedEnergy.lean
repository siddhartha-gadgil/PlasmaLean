/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyContinuous
public import PlasmaLean.Design.CircularMovingGraphRelRetardedWhole

/-! # Endpoint energy with actual cooling on a fixed winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)
open GraphMetric GraphMetric.LaunchCap CoilControl

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction

open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Sample


def rawCooling (b : Calibrated) (P : Parameters) (L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (t : ℝ) : ℝ :=
  ∫ x, Rel.Transfer.rawLoss b P (Transport.stateAt L g t x)

/-- The Maxwell energy here excludes the prescribed static winding field. -/
structure RawEnergy (b : Calibrated) (P : Parameters) (T L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (x₀ : Total) (V : MaxwellGroup.State)
    (J : ℝ → MaxwellGroup.State) : Prop where
  cooling : IntervalIntegrable (rawCooling b P L g) volume 0 T
  sign : ∀ᵐ t ∂volume.restrict (Ioc 0 T), 0 ≤ rawCooling b P L g t
  balance : ∃ E : ℝ → ℝ, ContinuousOn E (Icc 0 T) ∧
      E =ᵐ[volume.restrict (Ioc 0 T)] phaseMoment L g (energy masses) ∧
      E 0 = moment (energy masses) 0 x₀ ∧
      ∀ t ∈ Icc 0 T, ‖forced V (fun r => -J r) t‖^2/2 + E t +
        (∫ r in (0:ℝ)..t, rawCooling b P L g r) = ‖V‖^2/2 + moment (energy masses) 0 x₀

variable {L C R M F T : ℝ} {l : 0 ≤ M} {hi : Collision.A+7000 ≤ F}
    {P : Parameters} {b : Calibrated}
    {Y : Fin 6 → ℕ → Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Spacetime → Space → ℝ} {q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {τ : ℕ → ℝ} {f : ℕ → ℝ → Total}
    {H : Space → Space} {x₀ : Total} {V : MaxwellGroup.State} {J : ℝ → MaxwellGroup.State}

theorem Sample.raw_energy
    (w : Sample τ f T L C (fun _ => 0) (Sensors.radial _ l F hi) P Y z g)
    (d : GlobalDynamics (Sensors.radial _ l F hi) b P masses q rate T L R g x₀ V H J)
    (j : GlobalEnergy (Sensors.radial _ l F hi) b P T L g x₀ V J) (pt : 0 ≤ T) (fl : L ≤ F) :
    RawEnergy b P T L g x₀ V J := by
  let s := Sensors.radial _ l F hi
  have eq : totalCooling s b P L g =ᵐ[volume.restrict (Ioc 0 T)] rawCooling b P L g := by
    filter_upwards [d.dynamics.raw fl] with t v
    exact integral_congr_ae (v.mono (fun _ h => h.2))
  obtain ⟨E,c,e,a,y⟩ := GlobalEnergy.representative w d j pt
  refine ⟨?_,?_,E,c,e,a,?_⟩
  · apply (w.cooling_full d pt).congr_ae
    rw [uIoc_of_le pt]
    exact eq
  · filter_upwards [eq,d.cooling_nonneg] with t h n
    exact n.trans_eq h
  intro t ht
  have i := ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) eq
  rw [intervalIntegral.integral_of_le ht.1,← integral_congr_ae i,
    ← intervalIntegral.integral_of_le ht.1]
  exact y t ht

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
