/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityTime
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityFields

/-! # Six kinetic estimates for the actual limiting phase -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

/-- Every species has the same simultaneous kinetic estimate. The
weak phase is integrated on its full momentum support. -/
theorem phase_bound (ref : ReferenceCell a s P 10 L Y V')
    {Z : ℕ → ℝ} {B : ℝ} (lim : Tendsto Z atTop (𝓝 B)) (nn : 0 ≤ B)
    (est : ∀ᶠ n in atTop, Near 0 b d 10 pt Y (r.k n) (r.run n).u₀
      (r.run n).u (r.run n).f (Z n)) (i : Fin 6) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10),
      (∫ x in ball b d, ∫ p, (r.g i (WithLp.toLp 2 (t,x)) p - Y i (t,p))^2 ∂Average.ν L) ≤ B := by
  let D := Discrepancy.window 10 b d ×ˢ (univ : Set Space)
  have m : MeasurableSet D := window_meas.prod MeasurableSet.univ
  have a : (Discrepancy.phase 10 L).restrict D = coneMeasure 10 b d L := by
    have sub : Discrepancy.window 10 b d ⊆ Pulse.slab 10 := fun _ h => h.1
    rw [Discrepancy.phase,← Measure.restrict_prod_eq_prod_univ,Measure.restrict_restrict window_meas,
      inter_eq_left.mpr sub]
  have w := restrict (Discrepancy.input r.sample i) m
  rw [a] at w
  have g := r.sample.bound i
  have mg : MemLp (Function.uncurry (r.g i)) 2 (coneMeasure 10 b d L) := by
    refine (memLp_const (stopBudget P 10 N)).mono' g.1.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Function.uncurry,Real.norm_of_nonneg (g.2 _ _).1]
    exact (g.2 _ _).2
  let X := fun i (z : Spacetime) (p : Space) => Y i (z.fst,p)
  have c : Continuous (Function.uncurry (X i)) :=
    (ref.smooth i).continuous.comp
      (show Continuous (fun y : Spacetime × Space => (y.1.fst,y.2)) by fun_prop)
  obtain ⟨M,l⟩ := (ref.compact i).exists_bound_of_continuous (ref.smooth i).continuous
  have mh : MemLp (Function.uncurry (X i)) 2 (coneMeasure 10 b d L) :=
    (memLp_const M).mono' c.aestronglyMeasurable (ae_of_all _ fun _ => l _)
  apply weak_time w _ mg mh (lim.comp r.sample.mono.tendsto_atTop) nn
  · have ex : ∀ᵐ z ∂volume.restrict (Discrepancy.window 10 b d), ∀ᵐ p, X i z p = Y i (z.fst,p) :=
      ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
    filter_upwards [r.sample.mono.tendsto_atTop.eventually (est.and r.full)] with n hn
    have hit : 10 ≤ (r.run (r.z n)).time := hn.2.ge
    filter_upwards [sample_slice r.sample i n hit
      (fun t j => Sample.initial_square ((r.run _).pulse.evolution.box t
        (Icc_subset_Icc_right hit j))) ref.mem ref.agrees ex,ae_restrict_mem measurableSet_Ioo]
        with t p ht
    simp only [sq_abs] at p
    exact p.trans (hn.1 t (Ioo_subset_Icc_self ht)).1
  · intro n
    have : IsFiniteMeasure ((Discrepancy.phase 10 L).restrict D) := by rw [a]; infer_instance
    rw [← a]
    refine (memLp_const s.v.M).mono' (r.sample.observations.joint i n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (r.sample.observations.box i n)] with x hx
    rw [Function.uncurry,Real.norm_of_nonneg hx.1]
    exact hx.2

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
