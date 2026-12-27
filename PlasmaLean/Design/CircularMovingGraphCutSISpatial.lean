/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutSIUniform

/-! # Reduction of the spatial pulse test to the thermal kinetic system -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Metric PhaseMoment Bath.Burn.Retain
open Bath.Burn Bath.Burn.Rel
namespace SI


open Bath.Burn.Rel.Kernel

variable {W A O E bad : Set Space} {a : Preparation} {c N t R : ℝ} {x : Space}
  {z : Zone a c 1} {w : Zone a c 0.9}

namespace System
variable {s : System W} {p : Powers}

variable {H M : ℝ}

def densityLimit (H : ℝ) := max H (4*H*maxSpeed^2)

def envelope (H : ℝ) := max (profileLimit H) (densityLimit H+12*H*maxSpeed^2)

theorem Locality.readings (e : s.Locality p z w A O R) (b : Cover A O bad R)
    (u : s.Uniform p H) (j : s.Sources p) (ha : a.Sharp) (E : Set Space) :
    LocalData (z.reference ha) (w.reference ha) (densityLimit H)
      A O E bad (s.signals p) (s.meter.extra (s.signals p)) := by
  have lim : H ≤ densityLimit H := le_max_left _ _
  constructor
  · intro t h
    have eq : (fun x => (s.signals p).lab t x - s.meter.extra (s.signals p) t x) =
        fun x => ∑ i, s.meter.raw i t x := by
      funext x
      simp [Thermal.extra]
    rw [eq]
    refine density (u.base.trans lim) (Finset.measurable_fun_sum _ fun i _ => s.raw_meas i t)
      (fun x => (s.sum_limit t x).trans ?_) (zone_bound z h).2.1 (zone_bound w h).2.1 ?_
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left u.count (by norm_num)) (sq_nonneg _))
    filter_upwards [e.away b h E] with x hx
    exact Split.eq hx (fun k => k.fixed.sum_raw) (fun k => k.fixed.sum_raw)
      (fun k => k.empty.sum_raw)
  · intro t h i
    refine CellDensity.raise (density u.base (s.count_meas _ t) (fun x =>
      (s.count_limit _ t x).trans u.count) ((zone_bound z h).1 i) ((zone_bound w h).1 i) ?_) lim
    filter_upwards [e.away b h E] with x hx
    exact hx.number i
  · intro t h
    have m : Measurable (p.release t) :=
      j.nuclear.meas.comp ((measurable_const (a := t)).prodMk measurable_id)
    refine CellDensity.raise (density u.base m (u.nuclear t h)
      (zone_bound z h).2.2.1 (zone_bound w h).2.2.1 ?_) lim
    filter_upwards [e.away b h E] with x hx
    exact Split.eq hx (fun k => k.nuclear) (fun k => k.nuclear) (fun k => k.nuclear)
  intro t h
  have m : Measurable (p.alpha t) :=
    j.heat.meas.comp ((measurable_const (a := t)).prodMk measurable_id)
  refine CellDensity.raise (density u.base m (u.heat t h)
    (zone_bound z h).2.2.2 (zone_bound w h).2.2.2 ?_) lim
  filter_upwards [e.away b h E] with x hx
  exact Split.eq hx (fun k => k.alpha) (fun k => k.alpha) (fun k => k.alpha)

/-- No regional moment coincidences, signed fluxes, tolerances or cell
averages are assumed. The scale bound comes solely from H. -/
theorem spatial (e : s.Locality p z w A O R) (u : s.Uniform p H) (j : s.Sources p)
    (ha : a.Sharp) (ma : MeasurableSet A) (mo : MeasurableSet O)
    (mw : MeasurableSet W) (sub : E ⊆ W) (fin : volume E ≠ ⊤)
    (b : Cover A O bad R) (m : envelope H ≤ M) :
    SpatialData (z.reference ha) (w.reference ha) A O W E bad R M (s.signals p) s.meter := by
  obtain ⟨l,r⟩ := max_le_iff.mp m
  refine ⟨s.local_laws p mw fin j (e.initial.launch E),⟨j.nuclear.timed fin,
    j.heat.timed fin,j.lightLoss.timed fin,j.other.timed fin,(s.bounded_work p).timed fin⟩,
    ?_,e.profiles b u ha ma mo sub l,densityLimit H,maxSpeed,s.maxCount,?_,
    s.thermal p mw fin ?_,e.readings b u j ha E⟩
  · intro i t h
    filter_upwards [e.exterior t h] with x hx
    exact fun l => (hx l).quiet _
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left u.count (by norm_num)) (sq_nonneg _))) r
  intro i t h
  filter_upwards [ae_restrict_of_ae (e.clear t h)] with x hx
  exact fun l r => (hx l r).quiet _

end System

end SI
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
