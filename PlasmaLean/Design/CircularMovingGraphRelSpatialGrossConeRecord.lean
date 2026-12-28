/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossConeSignals

/-! # Causal survival on all positive labels of one measured run -/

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


namespace Device
open Gross.Cone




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



/-- The causal estimates apply to arbitrary regular cuts, including
cuts intersecting the transition layer. No condition on their area or
on the diameter of a homogeneous margin is required. -/
theorem survival_on (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s
    (fun i z => α i/z^3) d.W C Λ tol) {D : Set Space}
    (a : Regular D) (sub : D ⊆ Dilation.back (SI.light*Λ) ⁻¹' d.W) :
    Ledger D r.system r.input.state.signals := by
  have mw := d.wall.wall.op.measurableSet.preimage (show Measurable (Dilation.back (SI.light*Λ))
    by unfold Dilation.back; fun_prop)
  exact ledger a sub r.system r.input.powers mw r.valid.reactions.toMoments

/-- A lower bound for the actual observations, over every subinterval.
The cone retains the signed consumption of D and T and leaves the
electron source zero. The full ledger also retains the local helium
source and the signed electrical work in the kinetic energy channels. -/
theorem Record.survival (rec : d.Record p o draw E₀ B₀ Z F r) :
    ∀ q ∈ Ioc (0:ℝ) 1, Ledger (p.U q) r.system r.input.state.signals ∧
      ∀ i, ∀ a ∈ I, ∀ t ∈ I, a ≤ t →
        Cuts.mass (safe (p.U q) t a) (r.input.state.signals.count i) a +
          (∫ z in a..t, Gross.Cone.rate (p.U q) t (r.input.state.signals.consumption i) z) ≤
          (((o.history r).volume q).species i).inventory t := by
  intro q hq
  have u := Ioc_subset_Icc_self hq
  have e := survival_on r (p.labels.cuts.reg q u)
    ((p.labels.cuts.sub_E u).trans (subset_closure.trans p.labels.wall))
  refine ⟨e,?_⟩
  intro i a ha t ht at'
  rw [(rec.readings.passed.recorded.meter q hq).count t ht i]
  exact (e.particles i a ha t ht at').2

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
