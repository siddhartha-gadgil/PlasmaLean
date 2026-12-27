/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelReactionInput

/-! # Four marginals of the same accepted reaction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species
open scoped ENNReal

/-- Sample measure for a local pair of incoming momenta and an emission angle. -/
abbrev draws : Measure Draw := (cap.prod cap).prod isotropic

/-- Selection of one physical momentum from a collision. -/
abbrev Outcome := Space × Space → Direction → Space

/-- Each nonnegative reaction term is a marginal of the same finite event law.
Bounded compression is common to both removal and birth terms. -/
structure Outlet (out : Outcome) : Prop where
  cont : Continuous (Function.uncurry out)
  compression : ∃ C : ℝ, 0 < C ∧ ∀ c,
    (draws.restrict (active c)).map (Function.uncurry out) ≤ ENNReal.ofReal C • volume

/-- The input particle removed by the deuterium loss term. -/
def takeD : Outcome := fun z _ => z.1

/-- The input particle removed by the tritium loss term. -/
def takeT : Outcome := fun z _ => z.2

/-- The chart estimate for either product restricts to the incident cap. -/
theorem outlet_channel {out : Outcome} (o : Channel out) : Outlet out := by
  obtain ⟨C,p,h⟩ := compression_pos
  exact ⟨o.continuous,C,p,h out o cap_le cap_le⟩

/-- Projection onto the two incident particles removes the independent
direction law without changing the pair measure. -/
theorem incident_projection : draws.map Prod.fst = cap.prod cap := by
  rw [draws,Measure.map_fst_prod,measure_univ,one_smul]

/-- Uniform compression for a coordinate projection on the incoming box. -/
theorem outlet_projection {out : Outcome} (co : Continuous (Function.uncurry out))
    (h : draws.map (Function.uncurry out) = cap univ • cap) : Outlet out := by
  refine ⟨co,cap.real univ + 1,add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one,?_⟩
  intro c
  refine le_trans (Measure.map_mono Measure.restrict_le_self co.measurable) ?_
  rw [h]
  refine le_trans (_root_.smul_le_smul_left _ cap_le) ?_
  intro s
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  have k : cap univ = ENNReal.ofReal (cap.real univ) :=
    (ENNReal.ofReal_toReal (measure_ne_top cap univ)).symm
  exact mul_le_mul_left (k.le.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))) _

/-- The deuterium loss distribution has bounded compression. -/
theorem outlet_D : Outlet takeD := by
  apply outlet_projection continuous_fst.fst
  change draws.map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst,incident_projection,
    Measure.map_fst_prod]

/-- The tritium loss distribution has the same compression bound. -/
theorem outlet_T : Outlet takeT := by
  apply outlet_projection continuous_fst.snd
  change draws.map (Prod.snd ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_snd measurable_fst,incident_projection,
    Measure.map_snd_prod]

/-- The helium born is the actual positive-energy boosted product. -/
theorem outlet_alpha : Outlet alpha := outlet_channel channels.1

/-- The corresponding neutron is drawn from the same event. -/
theorem outlet_neutron : Outlet neutron := outlet_channel channels.2

variable {p : ℝ≥0∞} {out : Outcome} (P : Parameters)

/-- Measure-valued outcome before placing it into its species component. -/
def law (out : Outcome) (u : Fiber p) :=
  gain cap cap (scaledRate P.c P.q) out (feed P u 0) (feed P u 1)

/-- Density for each of the four outcomes relative to full momentum volume. -/
def density (out : Outcome) (u : Fiber p) := birthDensity (law P out u)

/-- The lifted event density is a bounded integrable weight. -/
theorem event (u : Fiber p) :
    Weight (draws.restrict (active P.c)) (fun y : Draw =>
      pairDensity (scaledRate P.c P.q) (feed P u 0) (feed P u 1) y.1) :=
  ((feed_weight P u 0).event (feed_weight P u 1) P.hc P.hq).restrict _

/-- The four laws are finite, absolutely continuous and have bounded densities. -/
theorem Outlet.regular (o : Outlet out) (u : Fiber p) :
    IsFiniteMeasure (law P out u) ∧ law P out u ≪ volume ∧
      Weight volume (density P out u) := by
  obtain ⟨C,t,b⟩ := o.compression
  rw [density,law,gain_active]
  exact (event P u).transport o.cont.measurable t.le (b _)

/-- The same total rate is obtained on every outlet. -/
theorem Outlet.integral (o : Outlet out) (u : Fiber p) :
    (∫ x, density P out u x) =
      count cap cap (scaledRate P.c P.q) (feed P u 0) (feed P u 1) := by
  obtain ⟨v,b,_⟩ := o.regular P u
  have i := feed_weight P u 0
  have j := feed_weight P u 1
  have h := (scaledRate_bound P.hc P.q).gain_count
    (fun x => mul_nonneg P.hq (accepted_range P.hc x).1)
    ⟨i.meas,i.nonneg,i.finite⟩ ⟨j.meas,j.nonneg,j.finite⟩ o.cont
  have e := birth_test b (fun _ => 1)
  simpa only [density,mul_one,integral_const,smul_eq_mul] using
    e.trans (by rw [integral_const,smul_eq_mul,mul_one]; exact h)

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
