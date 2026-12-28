/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityGainSI

/-! # Prescribed plant readings and measured radial electric field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer PhotonCost
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {r' : CompleteRun v H x y (Spatial.chargeUnit ε) 10 pt P P₀ R N Q L s rate Λ tol}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}

/-- The independent wall and cycle measurements remain those of
the supplied plant. No output or plant model is inferred from gain. -/
def withPlant (h : PulseHistory 10) (p : Burn.Operating.Plant) : PulseHistory 10 :=
  { h with
    wallTemperature := p.temp
    wallHeatFlux := p.flux
    drawnCycleElectric := p.drawn
    grossCycleElectric := 0 }

theorem measured_plant (h : MeasuredLedger l') {p : Burn.Operating.Plant} (s : p.Safe) :
    MeasuredLedger (withPlant l' p) :=
  ⟨⟨h.heat,h.particles⟩,h.alpha,h.radiation,h.fusion,h.auxiliary,h.fueling,h.other,h.sealed,
    h.startup,p,s,rfl,rfl,rfl,rfl⟩

theorem GainRecord.plant (h : GainRecord q σ a.p P u tol electric l')
    {p : Burn.Operating.Plant} (s : p.Safe) :
    GainRecord q σ a.p P u tol electric (withPlant l' p) := by
  obtain ⟨r,e,d,l,energy,launch⟩ := h.toObserved
  exact ⟨⟨⟨r.meter,r.heat,r.particles,r.fusion,r.dep⟩,e,⟨d.1,d.2⟩,measured_plant l s,
    energy,launch⟩,h.launch_pos,h.launch_le,h.gain,h.kinetic⟩

/-- The electric signal equals the limit of normalized flux probes at
every positive cut. It is computed from this solution's total charge. -/
structure Logged (q : Survey v W B d D Λ) (σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W))
    (b : Calibrated) (P : Parameters) (u : ℝ → Space → Cell)
    (ε tol : ℝ) (p : Burn.Operating.Plant) (h : PulseHistory 10) : Prop
    extends GainRecord q σ b P u tol
      (Cuts.electric q.Z ε (Operation.input σ b P u).state.charge) h where
  field : ∀ r ∈ Ioc (0:ℝ) 1, 0 < perimeter (q.Z r) ∧ ∃ a C, Probe (q.Z r) a C ∧
    ∀ t ∈ Retain.I, Tendsto (fun j => -testFlux (a j) σ.E t / perimeter (q.Z r))
      atTop (𝓝 (h.radialElectricField r t))
  plant : h.wallTemperature = p.temp ∧ h.wallHeatFlux = p.flux ∧
    h.drawnCycleElectric = p.drawn ∧ h.grossCycleElectric = 0

theorem Instrumented.log (h : Instrumented r' W u σ F) (q : Survey v W B d D Λ)
    (pl : 0 < Λ) (pm : 0 ≤ P.A+10*N) (tr : Traced r' u)
    (g : Absorbed Λ u (released v Λ a.p P u 10)) (small : tol ≤ 1)
    {w : Burn.Operating.Plant} (pw : w.Safe) :
    ∃ l, Logged q σ a.p P u ε tol w l := by
  obtain ⟨l,j⟩ := h.record q small (Cuts.electric q.Z ε
    (Operation.input σ a.p P u).state.charge) pw
  have m := (gain_record pl pm tr h.thermal g j).plant pw
  refine ⟨withPlant l w,m,?_,rfl,rfl,rfl,rfl⟩
  rw [m.electric_eq]
  intro r hr
  exact q.tested.cuts.gauss (subset_closure.trans q.tested.wall) h.gauss hr

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
