/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialCanonicalWall

/-! # SI moment invariance under changes of representative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
open Bath.Burn.Retain PlasmaLean.Contract

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W B : Set Space} {lo hi : ℝ}

/-- Vary the SI representatives and the uniform ceiling, while keeping
both the complete pulse and all cell functions fixed. -/
structure MeteredRun.Same {D : ℝ} (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ)
    (z : MeteredRun v H x y ε P P₀ R N Q L s rate W D Λ) : Prop where
  run : r.run = z.run
  cells : r.cells = z.cells

namespace MeteredRun.Same
variable {D : ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ}
    {z : MeteredRun v H x y ε P P₀ R N Q L s rate W D Λ} (h : r.Same z)
include h

/-- The phase density extended by zero agrees in the entire momentum space.
Consequently all velocity moments agree even for different cap radii. -/
theorem integrate {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (i : Fin 4) (t : ℝ) (x : Space) (w : Space → ℝ → T) (hw : ∀ p, w p 0 = 0) :
    (∫ p, w p ((r.system.u i).f t x p) ∂PhaseMoment.cap (r.system.u i).R) =
      ∫ p, w p ((z.system.u i).f t x p) ∂PhaseMoment.cap (z.system.u i).R := by
  have a := r.certified.thermal.density i t x
  rw [h.cells] at a
  rw [PhaseMoment.cap,PhaseMoment.cap,← integral_indicator measurableSet_ball,
    ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [a,z.certified.thermal.density i t x] with p hp hq
  have e := congrArg (w p) (hp.symm.trans hq)
  by_cases m : p ∈ ball (0:Space) (r.system.u i).R <;>
    by_cases n : p ∈ ball (0:Space) (z.system.u i).R <;>
      simp only [indicator,m,n,ite_true,ite_false,hw] at e ⊢ <;> exact e

/-- All scalar moments agree at every time and position. -/
theorem moment (i : Fin 4) (w : Space → ℝ) :
    (r.system.u i).moment w = (z.system.u i).moment w := by
  funext t x
  exact h.integrate i t x (fun p q => w p * q) (fun _ => mul_zero _)

/-- The SI transport velocities are fixed, hence the fluxes agree too. -/
theorem transport (i : Fin 4) (w : Space → ℝ) :
    PhaseMoment.mean (r.system.u i).R (Cuts.transport (r.system.u i).f (r.system.u i).V w) =
    PhaseMoment.mean (z.system.u i).R (Cuts.transport (z.system.u i).f (z.system.u i).V w) := by
  rw [r.system.velocity,z.system.velocity]
  funext t x
  exact h.integrate i t x (fun p q => (w p * q) • SI.speed i p) (by simp)

/-- The thermal profiles agree as fields before the spatial average. -/
theorem meter : r.system.meter = z.system.meter := by
  unfold SI.System.meter
  congr 1
  · exact funext fun i => h.moment i _
  · funext i t x
    unfold Capped.current
    rw [h.transport]
  · funext i
    unfold Capped.raw Capped.rawWeight
    rw [r.system.velocity,z.system.velocity,h.moment]

/-- Fast helium and all four thermal number densities give the same charge. -/
theorem charge : r.input.state.charge = z.input.state.charge := by
  change r.system.meter.charge (Operation.fast r.cells) =
    z.system.meter.charge (Operation.fast z.cells)
  rw [h.meter,h.cells]

/-- Slice-wise agreement inside the vessel, including both endpoints. -/
theorem fields (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ w ∂volume, Dilation.back (SI.light*Λ) w ∈ W →
      r.system.E t w = z.system.E t w ∧ r.system.B t w = z.system.B t w := by
  have a := r.certified.fields t ht
  rw [h.run] at a
  filter_upwards [a,z.certified.fields t ht] with w hr hz hw
  exact ⟨(hr hw).1.trans (hz hw).1.symm,(hr hw).2.trans (hz hw).2.symm⟩
end MeteredRun.Same

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
