/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedContactBall

/-! # A tangency forces disproportionate occupation of arbitrarily thin layers -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Grazing
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

variable {f g : ℝ → Space} {v : Space}

def event (A : Set Space) : Set Book :=
  {z | ∃ t ∈ Ioo (0:ℝ) 10, t ∈ Ioo (z first).1 (z last).1 ∧
    particlePosition z t ∈ frontier A ∧
    ∀ᶠ s in 𝓝 t, particlePosition z s ∈ closure A}

theorem layer_interval (a : Along A) (p : Gross.Tree.Kinetic.Motion y i z) (l : z ∈ event A)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ t, Ioc (t-δ) t ⊆ Icc (z first).1 (z last).1 ∩ I ∧
      ∀ s ∈ Ioc (t-δ) t, particlePosition z s ∈ thickening (ε*δ) (frontier A) := by
  obtain ⟨t,h,j,k,m⟩ := l
  have c := (p.velocity t (Ioo_subset_Icc_self j)).hasDerivAt (Icc_mem_nhds j.1 j.2)
  obtain ⟨g,r,d,b⟩ := a c k m
  have q := (c.sub d).isLittleO.def e
  simp only [Pi.sub_apply,r,sub_self,smul_zero,sub_zero] at q
  have w : ∀ᶠ s in 𝓝 t, s ∈ Icc (z first).1 (z last).1 ∩ I :=
    inter_mem (Icc_mem_nhds j.1 j.2) (Icc_mem_nhds h.1 h.2)
  obtain ⟨ρ,u,v⟩ := Metric.mem_nhds_iff.mp (w.and (b.and q))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds u)] with δ (l : δ < ρ)
  have x (s : ℝ) (i : s ∈ Ioc (t-δ) t) : dist s t < δ := by
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr i.2)]
    linarith only [i.1]
  have n (s : ℝ) (i : s ∈ Ioc (t-δ) t) := v (mem_ball.mpr ((x s i).trans l))
  refine ⟨t,fun s i => (n s i).1,?_⟩
  intro s i
  refine mem_thickening_iff.mpr ⟨g s,(n s i).2.1,?_⟩
  rw [dist_eq_norm]
  exact (n s i).2.2.trans_lt (mul_lt_mul_of_pos_left (by rw [← dist_eq_norm]; exact x s i) e)

end Grazing

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
