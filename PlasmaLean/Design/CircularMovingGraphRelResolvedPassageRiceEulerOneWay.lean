/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerFace

/-! # Selection of the full one-way measure -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Chart
variable {k : Preparation}

/-- Physical momentum law, physical area and the selected sign. -/
def positive (j : Chart A X) (x : Zone k c 1) (i : Fin 4) (σ : ℝ) :=
  ∫ z in block x i ×ˢ Gross.angles, faceWeight x X i z * max (j.speed i σ z) 0

theorem take_sign (j : Chart A X) (reg : Cuts.Regular D)
    (Y : SI.System W) (x : Zone k c 1) (i : Fin 4) (σ : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∃ u ∈ tests Y i, (∀ s ∈ chamber D Y i 0 10, u.1 s ∈ Icc (0:ℝ) 1) ∧
      j.positive x i σ - ε < ∫ z in block x i ×ˢ Gross.angles,
        faceWeight x X i z * (j.speed i σ z * u.1 (mark X z)) := by
  let K := block x i ×ˢ angularCell
  have a : IsCompact K := (block_compact x i).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨u,m,b,c,e⟩ := j.selector a reg Y i σ
  let μ := volume.restrict (block x i ×ˢ Gross.angles)
  have d : ∀ᵐ z ∂μ, z ∈ K := by
    have h : MeasurableSet (block x i ×ˢ Gross.angles) :=
      (block_compact x i).measurableSet.prod (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [ae_restrict_mem h] with z k
    exact ⟨k.1,angles_le k.2⟩
  have w := faceWeight_cont x i j.smooth
  have f : Continuous (fun z => faceWeight x X i z * j.speed i σ z) :=
    w.mul j.speed_cont
  have t : Tendsto (fun n => ∫ z, faceWeight x X i z *
      (j.speed i σ z * (u n).1 (mark X z)) ∂μ) atTop (𝓝 (j.positive x i σ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖faceWeight x X i z * j.speed i σ z‖)
      (fun n => (w.mul (j.speed_cont.mul
        ((value_smooth (m n)).continuous.comp j.mark_cont))).aestronglyMeasurable)
      (incident_int (block_compact x i) f.norm) ?_ ?_
    · intro n
      filter_upwards [d] with z k
      rw [← mul_assoc,norm_mul,Real.norm_eq_abs ((u n).1 (mark X z)),
        abs_of_nonneg (c n z k).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (c n z k).2
    filter_upwards [d] with z k
    exact (e z k).const_mul _
  obtain ⟨n,l⟩ := (t.eventually (lt_mem_nhds (sub_lt_self _ p))).exists
  exact ⟨_,m n,b n,l⟩

end Chart

/-- The physical one-way surface integral satisfies the lower approximation
criterion for counting passages of material trajectories. -/
theorem Chart.approximate (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (g : protectedSI v W w Λ ⊆ D) (i : Fin 4) (σ : ℝ) :
    Approx D A r.system i σ (j.positive x i σ) := by
  intro ε p
  obtain ⟨u,m,c,k⟩ := j.take_sign reg r.system x i σ p
  obtain ⟨B,l,χ,w⟩ := window j.reg protectedSI_open q
  refine ⟨u,m,c,χ,w.smooth,w.bounded,w.tends,?_⟩
  exact (j.boundary_limit w r h reg l (l.trans g) m σ).eventually
    (le_mem_nhds k)

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
