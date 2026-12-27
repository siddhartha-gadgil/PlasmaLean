/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyTotal
public import PlasmaLean.Design.CircularMovingGraphRelRetardedEnergy

/-! # The energy ledger including the imposed field -/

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



open RelBackground

/-- The static magnetic field participates in the measured energy at
both endpoints. Particle energy includes rest energy. -/
def CoilEnergy (b : Calibrated) (P : Parameters) (T L : ℝ)
    (g : Fin 6 → Spacetime → Space → ℝ) (x₀ : Total) (V : MaxwellGroup.State)
    (H : Space → Space) (J : ℝ → MaxwellGroup.State) : Prop :=
  ∃ h : MemLp H 2 volume, ∃ E : ℝ → ℝ, ContinuousOn E (Icc 0 T) ∧
    E =ᵐ[volume.restrict (Ioc 0 T)] phaseMoment L g (energy masses) ∧
    E 0 = moment (energy masses) 0 x₀ ∧
    ∀ t ∈ Icc 0 T, ‖forced V (fun r => -J r) t + coilState h‖^2/2 + E t +
      (∫ r in (0:ℝ)..t, rawCooling b P L g r) =
        ‖V + coilState h‖^2/2 + moment (energy masses) 0 x₀

theorem RawEnergy.complete {P : Parameters} {b : Calibrated} {T L : ℝ}
    {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total} {V : MaxwellGroup.State}
    {H : Space → Space} {J : ℝ → MaxwellGroup.State}
    (e : RawEnergy b P T L g x₀ V J) (h : MemLp H 2 volume)
    (z : ∀ t ∈ Icc 0 T, let X := forced V (fun r => -J r) t
      ‖X + coilState h‖^2 - ‖V + coilState h‖^2 = ‖X‖^2 - ‖V‖^2) :
    CoilEnergy b P T L g x₀ V H J := by
  obtain ⟨E,c,j,i,d⟩ := e.balance
  refine ⟨h,E,c,j,i,?_⟩
  intro t ht
  have a := z t ht
  dsimp only at a
  linarith only [d t ht,a]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
