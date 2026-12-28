/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCellVector

/-! # Transfer from arbitrary individual ceilings to the operating controller -/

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

/-- Auxiliary caps may depend on the trajectory. The controlled
radial evolution starting inside the prescribed feasible set remains
there without changing any of the operating budgets or sensors. -/
theorem radial_allowed
    (src : Mild.Source (charges e) 10 (P.loss+Sensors.shift P) P.A N Q
      (combined P (s.theta a.p) (s.gain a.p P)))
    (h : Settings s P P.A Q L c) (ceiling : P.A+10*N ≤ s.v.M)
    (initial : i.cell 0 ∈ Allowed P.A N L 0) :
    ∀ t ∈ Icc (0:ℝ) 10, i.cell t ∈ Allowed P.A N L t := by
  obtain ⟨A,J,b⟩ := i.cover
  let A' := max s.v.M A
  have pa : 0 ≤ A' := (P.hA.trans h.bv).trans (le_max_left ..)
  let P' : Parameters := ⟨P.c,P.q,A',P.hc,P.hq,pa⟩
  let L' := max L J
  let R := max L' (Rel.Collision.A+7000)
  let s' := Sensors.radial A' pa R (le_max_right ..)
  have ps : ∀ p ∈ closedBall (0:Space) L', s'.v.χ p = 1 :=
    fun p hp => Transfer.Window.outer_plateau _ pa R p
      ((mem_closedBall_zero_iff.mp hp).trans (le_max_left ..))
  have ref : ReferenceCell a s' P' 10 L' i.profile i.cell :=
    ReferenceCell.plasma (b.enlarge _ (le_max_right ..) (le_max_right ..))
      h.hc h.hq le_rfl le_rfl le_rfl rfl ps
  obtain ⟨c,K,k,lip⟩ := continuous_vector a s' P'
  have ex : Expansion i.cell (vector a s' P') := by
    apply radial_expansion i (c.comp (continuous_id.prodMk i.continuous))
    intro t ht
    filter_upwards [ref.ode _ ht,vector_ae a s' P' t (i.cell t)] with y x w
    exact x.trans w.symm
  refine propagate src h.hl ex k (fun _ _ => lip _ _ _) ?_ initial
  intro t ht u hu
  have m : P.A+t*N ≤ P.A+10*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right ht.2 src.safe.growth) _
  have a₀ : P.A ≤ P'.A := h.bv.trans (le_max_left ..)
  have m' : P.A+t*N ≤ s'.v.M := (m.trans ceiling).trans (le_max_left ..)
  exact agree a (P:=P) (s:=s) (P':=P') (s':=s') rfl rfl a₀ (hu.1.mono (m.trans ceiling)) (hu.1.mono m') hu.2.1 h.fast rfl h.plateau
    (fun p hp => ps p (closedBall_subset_closedBall (le_max_left ..) hp)) hu.2.2 t

end Invariance

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
