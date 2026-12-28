/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeReadout

/-! # Smooth position–momentum product tests at every prescribed time -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {U : Set (Space × Mark)} {φ ψ : Space → ℝ}

theorem extend_period {a b : ℝ → ℝ} (c : ContinuousOn a I) (d : ContinuousOn b I)
    (e : ∀ᵐ s ∂period, a s = b s) (m : t ∈ I) : a t = b t := by
  have w : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 10), a s = b s := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact e
  by_cases j : t < 10
  · have z : 𝓝[>] t ≤ 𝓝[I] t := by
      apply le_inf nhdsWithin_le_nhds
      apply le_principal_iff.mpr
      exact mem_of_superset (Ioo_mem_nhdsGT j) fun _ h => ⟨m.1.trans h.1.le,h.2.le⟩
    exact tendsto_nhds_unique_of_frequently_eq ((c t m).tendsto.mono_left z)
      ((d t m).tendsto.mono_left z) (frequently_right w ⟨m.1,j⟩)
  have l : 0 < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10) (le_of_not_gt j)
  have z : 𝓝[<] t ≤ 𝓝[I] t := by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    exact mem_of_superset (Ioo_mem_nhdsLT l) fun _ h => ⟨h.1.le,h.2.le.trans m.2⟩
  exact tendsto_nhds_unique_of_frequently_eq ((c t m).tendsto.mono_left z)
    ((d t m).tendsto.mono_left z) (frequently_left w ⟨l,m.2⟩)

theorem RegularPaths.product (p : RegularPaths D y i h R) (l : Enclosed D y i)
    (f : GateTest φ) (g : GateTest ψ) (k : t ∈ I) :
    (∫ z, readout φ ψ z ∂frame R i t) =
    ∫ z, readout φ ψ z ∂Splice.observed D (cloud y i h) t := by
  have b : ∀ x, 0 ≤ (h*ψ) x := fun x => mul_nonneg (p.nonneg x) (g.range x).1
  obtain ⟨A,M,q⟩ := l.data (h:=h*ψ) (p.smooth.mul g.smooth) b
  have c : ContDiff ℝ ∞ (Current.fixed φ) := f.smooth.comp contDiff_snd
  rw [observed_readout D y i p.smooth p.nonneg f g]
  refine extend_period (p.continuous_frame f g) (q.toEvolution.continuous c) ?_ k
  filter_upwards [p.carried_slices] with s e
  rw [p.slice_iff.mp e,observed_readout D y i p.smooth p.nonneg f g]


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
