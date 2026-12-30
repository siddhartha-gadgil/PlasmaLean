/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitChange

/-! # An exterior passage gives a unit test at every sufficiently small scale -/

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
namespace SurfaceExit
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Mollifier
variable {f : Space → ℝ}

/-- Passage to the open exterior during the lifetime, before any
endpoint loss. Pure tangencies are not included in this event. -/
def passages (A : Set Space) (T : Set ℝ) : Set Book :=
  {z | ∃ a b : ℝ, a ≤ b ∧ Icc a b ⊆ Icc (z first).1 (z last).1 ∩ T ∧
    particlePosition z a ∈ A ∧ particlePosition z b ∉ closure A}

def charge (i : Fin 4) (f : Space → ℝ) (s : Gross.Tree.Kinetic.State) :=
  ENNReal.ofReal (cost f s.2.1 (SI.speed i s.2.2))

def score (i : Fin 4) (T : Set ℝ) (f : Space → ℝ) (z : Book) :=
  ∫⁻ t in Icc (z first).1 (z last).1 ∩ T, charge i f (travel z t)

theorem charge_meas (c : ContDiff ℝ 1 f) : Measurable (charge i f) :=
  ((continuous c).comp (continuous_snd.fst.prodMk
    ((SI.speed_smooth i).continuous.comp continuous_snd.snd))).measurable.ennreal_ofReal

theorem unit_step (c : ContDiff ℝ 1 f) (p : Gross.Tree.Kinetic.Motion y i z)
    (o : a ≤ b) (m : Icc a b ⊆ Icc (z first).1 (z last).1 ∩ T)
    (u : f (particlePosition z a) = 1) (v : f (particlePosition z b) = 0) :
    1 ≤ score i T f z := by
  have s := m.trans inter_subset_left
  have l := advance c o (fun t ht => (p.velocity t (s ht)).mono s)
    (p.continuous.mono s)
  rw [u,v,sub_zero] at l
  have e := ENNReal.ofReal_le_ofReal l
  rw [ENNReal.ofReal_one] at e
  have sub : Ioc a b ⊆ Icc (z first).1 (z last).1 ∩ T := Ioc_subset_Icc_self.trans m
  refine le_trans ?_ (lintegral_mono_set sub (f:=fun t => charge i f (travel z t)))
  have x : ContinuousOn (particlePosition z) (Icc a b) :=
    fun t j => ((p.velocity t (s j)).mono s).continuousWithinAt
  have h := (continuous c).comp_continuousOn (x.prodMk (p.continuous.mono s))
  have j := ((h.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set Ioc_subset_Icc_self)
  exact e.trans_eq (ofReal_integral_eq_lintegral_ofReal j (ae_of_all _ fun _ => le_max_right _ _))

theorem test (p : Gross.Tree.Kinetic.Motion y i z) (o : IsOpen A)
    (k : Bornology.IsBounded A) (j : z ∈ passages A T) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 1 ≤ score i T (fraction δ A) z := by
  obtain ⟨a,b,h,m,u,v⟩ := j
  obtain ⟨r,p₁,i₁⟩ := Metric.isOpen_iff.mp o _ u
  obtain ⟨s,p₂,i₂⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ v
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p₁),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p₂)] with δ (d : 0 < δ) l g
  exact unit_step ((smooth_fraction k d).of_le (by norm_num)) p h m
    (fraction_inside d ((ball_subset_ball (le_of_lt l)).trans i₁))
    (fraction_outside d o.measurableSet ((ball_subset_ball (le_of_lt g)).trans
      (i₂.trans (compl_subset_compl.mpr subset_closure))))

end SurfaceExit

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
