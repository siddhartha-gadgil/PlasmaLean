/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialScale
public import PlasmaLean.Design.CircularMovingGraphRelColumnSourceRep
public import PlasmaLean.Design.CircularMovingGraphRelEveryData
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Function.SimpleFunc.Basic

/-! # Joint representatives with every parameter retained -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
open Fields MeasureTheory Set Filter Topology Metric Column Sample FieldData
open GraphMetric GraphMetric.Cuts GraphMetric.Cuts.PhaseMoment Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime V)
open scoped ENNReal ContDiff RealInnerProductSpace
/-- Joint measurability with no exceptional parameter values. We choose the
first simple approximation in a summable sequence of norm tolerances
separately at each parameter. -/
theorem every_rep {Z : Type*} [MeasurableSpace Z] {F : Z → Cell}
    (h : StronglyMeasurable F) :
    ∃ G : Z → Species.Momentum → ℝ, Measurable (Function.uncurry G) ∧
      ∀ z, ⇑(F z) =ᵐ[Species.μ] G z := by
  classical
  let b := fun k : ℕ => (2⁻¹ : ℝ≥0∞)^k
  have s : ∀ k z, ∃ n, edist (h.approx n z) (F z) < b k := by
    intro k z
    have u : 0 < b k := bot_lt_iff_ne_bot.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top))
    exact ((h.tendsto_approx z).eventually (Metric.eball_mem_nhds _ u)).exists
  let v := fun k z => h.approx (Nat.find (s k z)) z
  let g := fun k (z : Z × Species.Momentum) => v k z.1 z.2
  have mg (k) : Measurable (g k) := by
    have m (n) : StronglyMeasurable (fun z : Z × Species.Momentum => h.approx n z.1 z.2) :=
      (h.approx n).stronglyMeasurable_uncurry_comp Lp.stronglyMeasurable
    have me (n : ℕ) : Measurable (fun z : Z × Species.Momentum => edist (h.approx n z.1) (F z.1)) := by
      simp_rw [edist_dist]
      exact (((h.approx n).stronglyMeasurable.dist h).measurable.comp measurable_fst).ennreal_ofReal
    exact Measurable.find (fun n => (m n).measurable)
      (fun n => measurableSet_lt (me n) measurable_const) (fun z => s k z.1)
  refine ⟨fun z p => limUnder atTop (g · (z,p)),
    (StronglyMeasurable.limUnder (l := atTop) (f := g) fun k => (mg k).stronglyMeasurable).measurable,fun z => ?_⟩
  have y : (∑' k, edist (v k z) (F z)) < ⊤ := by
    refine lt_of_le_of_lt (tsum_le_tsum (g := b) (fun k => ?_))
      (tsum_geometric_lt_top.mpr (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two))
    exact (Nat.find_spec (s k z)).le
  have j := TauCeti.ae_tendsto_of_tsum_eLpNorm_sub_ne_top (μ := Species.μ) (p := 1) le_rfl
    (f := fun k => ⇑(v k z)) (g := ⇑(F z)) (fun _ => Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) (by simpa only [← Lp.edist_def] using y.ne)
  filter_upwards [j] with p hp
  exact hp.limUnder_eq.symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Spatial
