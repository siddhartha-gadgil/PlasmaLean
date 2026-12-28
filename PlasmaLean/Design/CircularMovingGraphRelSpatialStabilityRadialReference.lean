/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityRadialAllowed

/-! # Reference cells under the original operating caps -/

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

open Pulse SheetRun
namespace Stability

namespace Invariance


variable {a : Rel.Kernel.Preparation} {c ρ e : ℝ} {z : Rel.Kernel.Zone a c ρ}
    {s : Sensors} {P : Parameters} {N Q L : ℝ} (i : Inventory z)


/-- Any calibrated radial solution whose launch fits the fixed
bounds can be used directly by the spatial weak-strong cone. -/
theorem radial_reference
    (src : Mild.Source (charges e) 10 (P.loss+Sensors.shift P) P.A N Q
      (combined P (s.theta a.p) (s.gain a.p P)))
    (h : Settings s P P.A Q L c) (ceiling : P.A+10*N ≤ s.v.M)
    (initial : i.cell 0 ∈ Allowed P.A N L 0) :
    ReferenceCell a s P 10 L i.profile i.cell := by
  have u := radial_allowed i src h ceiling initial
  refine ⟨i.smooth,i.compact,i.radial,fun _ _ => i.cell_ae _,?_,
    fun t ht => box_square (u t ht).1,fun t ht => (u t ht).2.2⟩
  intro t ht
  have b := u t (Ioo_subset_Icc_self ht)
  have k : P.A+t*N ≤ s.v.M :=
    (add_le_add_right (mul_le_mul_of_nonneg_right ht.2.le src.safe.growth) _).trans ceiling
  have eq := physical a t (b.1.mono k) b.2.1 h.fast h.plateau b.2.2
  have int := (L1.integrable_coeFn _).congr eq
  filter_upwards [i.derivative ht int (i.tested h.hc h.hq (Ioo_subset_Icc_self ht)),
    eq,vector_ae a s P t (i.cell t)] with y k m d
  exact k.trans (m.symm.trans d)

end Invariance

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
