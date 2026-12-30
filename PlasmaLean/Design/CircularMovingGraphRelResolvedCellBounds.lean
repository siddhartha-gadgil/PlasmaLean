/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCellOrigin

/-! # Pointwise bounds for the new launch representative -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial MeteredRun LocalEnergy

def Restricted (A N R L : ℝ) (a : Space) (u : Cell) : Prop :=
  Box (A+10*N) u ∧ Ceiling Mild.fuels A u ∧
    (∀ᵐ p ∂Species.μ, p.2 ∉ closedBall (0:Space) L → u p = 0) ∧
    (a ∉ closedBall (0:Space) R → u = 0)

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

theorem origin_bound (a : Space) :
    Restricted b.P.A b.N (Λ*b.R+10) L a (d.origin a) := by
  obtain ⟨j,r,_,_,_,_,pn,h,_⟩ := b.compatible
  have i : ∀ᵐ p ∂Species.μ, d.origin a p ∈ Icc 0 b.P.A := by
    filter_upwards [d.origin_ae a] with p k
    rw [k]
    exact ⟨(d.initial.cap _).1,(d.initial.cap _).2.trans j⟩
  refine ⟨i.mono fun _ k => ⟨k.1,k.2.trans (by linarith only [pn])⟩,
    i.mono fun _ k _ => k,?_,fun u => Lp.ext ?_⟩
  · filter_upwards [d.origin_ae a] with p k m
    rw [k]
    exact by_contra fun z => m (mem_closedBall_zero_iff.mpr
      ((d.initial.support _ z).2.trans (r.trans (h.trans d.room.le))))
  filter_upwards [d.origin_ae a,Lp.coeFn_zero ℝ 1 Species.μ] with p k l
  rw [k,l,Pi.zero_apply]
  exact by_contra fun z => u (closedBall_subset_closedBall
    (by linarith : Λ*b.R ≤ Λ*b.R+10) (b.volume d.length d.thin (d.initial.support _ z).1))

theorem open_bound (g : d.evolution.Traced z) {t : ℝ} {c : Cell}
    {U : Set Space} (o : IsOpen U) (m : a ∈ U) (j : ∀ᵐ p ∂volume, p ∈ U → z t p = c) :
    Restricted b.P.A b.N (Λ*b.R+10) L a c := by
  have hit {V : Set Space} (op : IsOpen V) (i : a ∈ V) : ∃ p ∈ V, z t p = c := by
    have : (ae (volume.restrict (V ∩ U))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp
        (Measure.measure_pos_of_mem_nhds volume ((op.inter o).mem_nhds ⟨i,m⟩)).ne')
    obtain ⟨p,k,l⟩ := ((ae_restrict_mem (μ:=volume) (op.inter o).measurableSet).and
      (ae_restrict_of_ae j)).exists
    exact ⟨p,k.1,l k.2⟩
  obtain ⟨p,_,h⟩ := hit o m
  refine ⟨h ▸ g.box t p,h ▸ g.fuel t p,h ▸ g.support t p,?_⟩
  intro l
  obtain ⟨p,k,j⟩ := hit isClosed_closedBall.isOpen_compl l
  exact j.symm.trans (g.spatial t p k)
end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
