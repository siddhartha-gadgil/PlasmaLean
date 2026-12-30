/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedDepartureInitial

/-! # Rational positive-time tests of outgoing initial speed -/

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
namespace Departure
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree
variable {r v T : ℝ} {x : Space}

def scale (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_mono : Antitone scale := by
  intro m n h
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem scale_lim : Tendsto scale atTop (𝓝 (0:ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def fast (i : Fin 4) (v : ℝ) :=
  active 0 ∩ {z | v < ‖particleVelocity i z 0‖}

def lag (q : ℝ) (v : ℝ) :=
  {z : Book | (z last).1 < q ∨ dist (particlePosition z q) (particlePosition z 0) ≤ v*q}

def delayed (i : Fin 4) (v : ℝ) (n : ℕ) :=
  fast i v ∩ ⋃ (q : ℚ) (_ : (q:ℝ) ∈ Ioc (0:ℝ) (scale n)), lag q v

theorem position_meas (t : ℝ) : Measurable (fun z => particlePosition z t) :=
  (recovered_meas.comp measurable_prodMk_right).snd.fst

theorem fast_meas : MeasurableSet (fast i v) :=
  active_meas.inter (measurableSet_lt measurable_const
    (((SI.speed_smooth i).continuous.measurable.comp
      (recovered_meas.comp measurable_prodMk_right).snd.snd).norm))

theorem lag_meas {q : ℝ} : MeasurableSet (lag q v) :=
  (measurableSet_lt (show Measurable (fun z : Book => (z last).1) from
    (measurable_pi_apply last).fst) (measurable_const (a:=q))).union
    (measurableSet_le ((position_meas q).dist (position_meas 0)) (measurable_const (a:=v*q)))

theorem delayed_meas (n : ℕ) : MeasurableSet (delayed i v n) :=
  fast_meas.inter (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => lag_meas)

theorem delayed_mono : Antitone (delayed i v) := by
  intro m n h z j
  obtain ⟨q,w,k⟩ := mem_iUnion₂.mp j.2
  exact ⟨j.1,mem_iUnion₂.mpr ⟨q,⟨w.1,w.2.trans (scale_mono h)⟩,k⟩⟩

theorem fast_motion (p : Gross.Tree.Kinetic.Motion y i z) (l : 0 < (z last).1)
    (h : z ∈ fast i v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), z ∉ lag t v := by
  have x := p.velocity 0 h.1
  let k := ‖particleVelocity i z 0‖
  have e : v < k := h.2
  have r := x.isLittleO.def (half_pos (sub_pos.mpr e))
  have s : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc (z first).1 (z last).1] 0 := by
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)]
      with t (q : 0 < t) (j : t < (z last).1)
    exact ⟨h.1.1.trans q.le,j.le⟩
  filter_upwards [r.filter_mono s,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)]
    with t j (q : 0 < t) (m : t < (z last).1)
  simp only [sub_zero,Real.norm_of_nonneg q.le] at j
  rintro (w|w)
  · exact m.not_gt w
  have a := norm_sub_norm_le (t • particleVelocity i z 0) (particlePosition z t-particlePosition z 0)
  rw [norm_sub_rev _ (particlePosition z t-particlePosition z 0),norm_smul,
    Real.norm_of_nonneg q.le] at a
  rw [dist_eq_norm] at w
  change t*k - _ ≤ _ at a
  linarith only [w,a,j,mul_pos (sub_pos.mpr e) q]

end Departure

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
