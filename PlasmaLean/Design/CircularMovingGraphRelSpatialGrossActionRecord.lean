/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossActionSharp

/-! # Sharp finite-displacement bounds for the measured SI records -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Action
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}

variable {D W A : Set Space} {M a b s t : ℝ} {ρ S : ℝ → Space → ℝ}
    {J : ℝ → Space → Space} {g : Space → ℝ}


theorem number_meas (u : Capped W) : Measurable (Function.uncurry u.number) :=
  (u.parts (h:=fun _ => 1) contDiff_const).meas_mean

theorem energy_meas (u : Capped W) (i : Fin 4) :
    Measurable (Function.uncurry (u.moment (SI.kinetic i))) :=
  (u.parts (SI.smooth i)).meas_mean

theorem lab_meas (y : SI.System W) : Measurable (Function.uncurry y.lab) := by
  change Measurable (fun z : ℝ × Space => (∑ i, (y.u i).moment (SI.kinetic i)) z.1 z.2)
  simp only [Finset.sum_apply]
  exact Finset.measurable_sum _ (fun i _ => energy_meas (y.u i) i)

def Resolved (D : Set Space) (ρ S : ℝ → Space → ℝ) (J : ℝ → Space → Space) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (μ : Measure Y) (B E : Y → ℝ) (X : Y → ℝ → Space),
    SpatialLaw D ρ S μ B E X ∧ Matches D J μ X ∧ Sharp D ρ J μ X

end Gross.Action

namespace Device
open Gross.Action Gross.Current

variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}


theorem Record.represent_density (rec : d.Record p o draw E₀ B₀ Z F r)
    {Q : Set Space → (ℝ → Space → ℝ) → (ℝ → Space → ℝ) → (ℝ → Space → Space) → Prop}
    (make : ∀ {D W A M ρ S J}, Gross.Action.Data D W A M ρ S J → Q D ρ S J) :
    Represented Q p.E r.system r.input.state.signals := by
  have k : Represented (fun D ρ S J => Measurable (Function.uncurry ρ) → Q D ρ S J)
      p.E r.system r.input.state.signals := rec.represent (fun e m => make ⟨e,m⟩)
  exact ⟨fun i => k.species i (number_meas _),fun i => k.thermal i (energy_meas _ i),
    fun i => k.particles i (number_meas _),k.energy (lab_meas r.system)⟩

theorem Record.sharp_paths (rec : d.Record p o draw E₀ B₀ Z F r) :
    Represented Resolved p.E r.system r.input.state.signals :=
  rec.represent_density Gross.Action.Data.sharp_paths

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
