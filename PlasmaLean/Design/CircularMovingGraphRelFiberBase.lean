/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PlasmaLean.Design.CircularMovingGraphRelJumpPairMix

/-! # Momentum fibers of the six-species phase density -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open Burn.Rel.Flight Burn.Rel.Flight.Species
open scoped ENNReal RealInnerProductSpace NNReal

abbrev Fiber (p : ℝ≥0∞) := Lp ℝ p Species.μ
abbrev Global (p : ℝ≥0∞) := Lp ℝ p ν
abbrev Bundle (p : ℝ≥0∞) [Fact (1 ≤ p)] := Lp (Fiber p) p (volume : Measure Space)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem nz (p : ℝ≥0∞) [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

theorem strong {E : Type} [MetricSpace E] [SecondCountableTopology E] {f : Space → E}
    (h : ∀ c, Measurable (fun x => dist (f x) c)) : StronglyMeasurable f := by
  let := borel E
  have : BorelSpace E := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro s hs
  choose r pr ir using fun x : s => Metric.isOpen_iff.mp hs x.val x.property
  let u (x : s) := Metric.ball x.val (r x)
  obtain ⟨t,ct,et⟩ := TopologicalSpace.isOpen_iUnion_countable u (fun _ => Metric.isOpen_ball)
  have eq : s = ⋃ i, u i := by
    exact Subset.antisymm (fun x a => mem_iUnion.mpr ⟨⟨x,a⟩,Metric.mem_ball_self (pr _)⟩)
      (iUnion_subset ir)
  rw [eq,← et,preimage_iUnion₂]
  exact MeasurableSet.biUnion ct (fun i _ => measurableSet_lt (h i.val) measurable_const)

omit [Fact (1 ≤ p)] in
theorem slice_meas (p : ℝ≥0∞) (pn : p ≠ 0) (hp : p ≠ ∞)
    (f : Phase → ℝ) (m : Measurable f) :
    Measurable (fun x : Space => eLpNorm (fun y => f (x,y)) p Species.μ) := by
  have a : Measurable (fun z => ‖f z‖ₑ ^ p.toReal) := by fun_prop
  have b := a.lintegral_prod_right' (ν := Species.μ)
  have e (x : Space) : eLpNorm (fun y => f (x,y)) p Species.μ =
      (∫⁻ y, ‖f (x,y)‖ₑ ^ p.toReal ∂Species.μ) ^ (1 / p.toReal) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal pn hp
      ((m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  simp_rw [e]
  exact b.pow_const _

def slice (u : Global p) (x : Space) : Fiber p := by
  classical
  exact if a : MemLp (fun y => u (x,y)) p Species.μ then a.toLp _ else 0

theorem slice_strong (hp : p ≠ ∞) (u : Global p) : StronglyMeasurable (slice u) := by
  classical
  have : Fact (p ≠ ∞) := ⟨hp⟩
  apply strong
  intro v
  have m := (Lp.stronglyMeasurable u).measurable
  have a : MeasurableSet {x : Space | MemLp (fun y => u (x,y)) p Species.μ} := by
    simp only [MemLp,inhmgELpNorm_eq_eLpNorm (Fact.out : 1 ≤ p)]
    exact measurableSet_lt (slice_meas p (nz p) hp u m) measurable_const
  have b := slice_meas p (nz p) hp (fun z => u z - v z.2)
    (m.sub ((Lp.stronglyMeasurable v).measurable.comp measurable_snd))
  let s := {x : Space | MemLp (fun y => u (x,y)) p Species.μ}
  let dec : DecidablePred (fun x => x ∈ s) := fun _ => Classical.propDecidable _
  have d := @Measurable.piecewise _ _ s _ _ _ _ dec a b.ennreal_toReal
    (measurable_const (a := dist (0 : Fiber p) v))
  refine Eq.mp (congrArg Measurable (funext ?_)) d
  intro x
  by_cases h : MemLp (fun y => u (x,y)) p Species.μ
  · rw [piecewise_eq_of_mem s _ _ (show x ∈ s from h),slice,dite_eq_left h,dist_edist,Lp.edist_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (h.coeFn_toLp.symm.sub EventuallyEq.rfl))
  · rw [piecewise_eq_of_notMem s _ _ (show x ∉ s from h),slice,dite_eq_right h]

end PlasmaLean.Circular.Construction.Flow.Persist.RelFiber
