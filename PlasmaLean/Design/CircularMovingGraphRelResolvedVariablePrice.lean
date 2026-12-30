/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableLevel

/-! # Linear strip volumes for actual interfaces -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Rel.Kernel.Local.Reaction Rel.Transfer
open MeteredRun Conduction Planar.Kinetic
namespace Orbit.Magnetic
namespace Interface
open InnerProductSpace
variable {O V : Set Space} {b : Dilute.FirstFlux.Surface O}
    {d : Space → ℝ} {x y n : Space} {R K δ : ℝ}

variable {B : Space → Space} {k : Collar B}

theorem price (g : Level b d) (c : IsCompact (closure k.Ω))
    (j : closure k.Ω ⊆ near_level b.F k.h) :
    ∃ H₀ > (0:ℝ), ∀ u ∈ Icc (0:ℝ) (1/2), volume.real (k.strip u) ≤ H₀*u := by
  obtain ⟨e,M,p,q,h⟩ := Inward.volume_bound b
  let K := volume.real (closure k.Ω) / e
  have m (u : ℝ) : k.strip u ⊆ closure k.Ω := fun _ i => i.1
  have z (u : ℝ) : volume (k.strip u) ≠ ⊤ :=
    measure_ne_top_of_subset (m u) c.measure_lt_top.ne
  have bound (u : ℝ) (pu : 0 < u) : volume.real (k.strip u) ≤ max M K * u := by
    rcases le_total u e with a|a
    · have sub : k.strip u ⊆ cthickening u (frontier O) := by
        intro x i
        obtain ⟨y,hy,l⟩ := interior_subset (j i.1)
        rw [g.front]
        exact mem_cthickening_of_dist_le x y u _ hy (l.trans i.2)
      have f : IsCompact (frontier O) := isCompact_iff_isClosed_bounded.mpr
        ⟨isClosed_frontier,b.regular.bd.closure.subset frontier_subset_closure⟩
      exact ((measureReal_mono sub f.cthickening.measure_lt_top.ne).trans
        (h u ⟨pu,a⟩)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) pu.le)
    refine (measureReal_mono (m u) c.measure_lt_top.ne).trans ?_
    exact ((div_le_iff₀ p).mp (show volume.real (closure k.Ω)/e ≤ max M K from
      le_max_right _ _)).trans (mul_le_mul_of_nonneg_left a (q.le.trans (le_max_left _ _)))
  refine ⟨max M K,q.trans_le (le_max_left _ _),?_⟩
  intro u a
  have t : Tendsto (fun s : ℝ => max M K*s) (𝓝[>] u) (𝓝 (max M K*u)) :=
    tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with s (w : u < s)
  exact (measureReal_mono (show k.strip u ⊆ k.strip s from fun _ i => ⟨i.1,i.2.trans w.le⟩)
    (z s)).trans (bound s (a.1.trans_lt w))

end Interface
end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
