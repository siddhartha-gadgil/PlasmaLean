/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureApprox
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityResolved

/-! # Passing the finite initial error to the limiting pulse by lower semicontinuity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P T L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e T p P P₀ R N Q L s rate a.data.total T)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap


def discrepancy (m : Solution v pw pl e T p P P₀ R N Q L s rate a.data.total T)
    (Y : Pulse.Exterior.Profile) (i : Fin 6) (t : ℝ) (z : Space) :=
  ∫ p, (m.g i (WithLp.toLp 2 (t,z)) p - Y i (t,p))^2 ∂Average.ν L

include g in
theorem Benchmark.pass_phase (ap : 0 ≤ A) (endtime : A < T)
    {Z : ℕ → ℝ} (lim : Tendsto Z atTop (𝓝 B)) (nn : 0 ≤ B)
    (est : ∀ᶠ n in atTop, Near 0 b r A ap Y (m.k n) (field v pw pl)
      (prefixHistory endtime.le (m.run n).u) (m.run n).f (Z n)) (i : Fin 6) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) A),
      (∫ x in ball b r, discrepancy a m Y i t x) ≤ B := by
  let D := Discrepancy.window A b r ×ˢ (univ : Set Space)
  have md : MeasurableSet D := window_meas.prod MeasurableSet.univ
  have a : (Discrepancy.phase T L).restrict D = coneMeasure A b r L := by
    have sub : Discrepancy.window A b r ⊆ Pulse.slab T := fun _ h => Ioo_subset_Ioo_right endtime.le h.1
    rw [Discrepancy.phase,← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict window_meas,
      inter_eq_left.mpr sub]
  have wk := Stability.restrict (Discrepancy.input m.sample i) md
  rw [a] at wk
  have ag := m.sample.bound i
  have mg : MemLp (Function.uncurry (m.g i)) 2 (coneMeasure A b r L) := by
    refine (memLp_const (stopBudget P T N)).mono' ag.1.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Function.uncurry,Real.norm_of_nonneg (ag.2 _ _).1]
    exact (ag.2 _ _).2
  let X := fun i (z : Spacetime) (p : Space) => Y i (z.fst,p)
  have c : Continuous (Function.uncurry (X i)) :=
    (g.ref.smooth i).continuous.comp
      (show Continuous (fun y : Spacetime × Space => (y.1.fst,y.2)) by fun_prop)
  obtain ⟨M,l⟩ := (g.ref.compact i).exists_bound_of_continuous (g.ref.smooth i).continuous
  have mh : MemLp (Function.uncurry (X i)) 2 (coneMeasure A b r L) :=
    (memLp_const M).mono' c.aestronglyMeasurable (ae_of_all _ fun _ => l _)
  apply Stability.weak_time wk _ mg mh (lim.comp m.sample.mono.tendsto_atTop) nn
  · have ex : ∀ᵐ z ∂volume.restrict (Discrepancy.window A b r), ∀ᵐ p, X i z p = Y i (z.fst,p) :=
      ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
    filter_upwards [m.sample.mono.tendsto_atTop.eventually (est.and (m.reach _ endtime))] with n hn
    have hit : A ≤ (m.run (m.z n)).time := hn.2
    filter_upwards [sample_slice m.sample i n hit
      (fun t j => Sample.initial_square ((m.run _).pulse.evolution.box t
        (Icc_subset_Icc_right hit j))) (fun _ j => g.ref.mem _ (Icc_subset_Icc_right endtime.le j))
      (fun _ j => g.ref.agrees _ (Icc_subset_Icc_right endtime.le j)) ex,ae_restrict_mem measurableSet_Ioo]
        with t p ht
    simp only [sq_abs] at p
    exact p.trans (hn.1 t (Ioo_subset_Icc_self ht)).1
  · intro n
    have : IsFiniteMeasure ((Discrepancy.phase T L).restrict D) := by rw [a]; infer_instance
    rw [← a]
    refine (memLp_const s.v.M).mono' (m.sample.observations.joint i n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (m.sample.observations.box i n)] with x hx
    rw [Function.uncurry,Real.norm_of_nonneg hx.1]
    exact hx.2

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
