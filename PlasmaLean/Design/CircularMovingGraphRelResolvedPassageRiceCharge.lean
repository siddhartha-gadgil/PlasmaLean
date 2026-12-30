/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceClock
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageBridge

/-! # Bounded side weights and the active generator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
namespace Matched
namespace Resolved
namespace Orbit
namespace Magnetic
namespace Passage

namespace Rice

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain Gross.Tree.Kinetic
open scoped Classical

variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}

open Gross.Tree Gross.Transition

/-- A possibly history-dependent multiplier bounded between zero and one. -/
structure Weight (w : Book → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry w)
  bound : ∀ z t, w z t ∈ Icc (0:ℝ) 1

variable {w h : Book → ℝ → ℝ} {g : Phase → ℝ}

theorem Weight.read (p : Weight w) (t : ℝ) : Measurable (fun z => w z t) :=
  p.meas.comp measurable_prodMk_right

theorem Weight.path (p : Weight w) (z : Book) : Measurable (w z) :=
  p.meas.comp measurable_prodMk_left

theorem Weight.norm (p : Weight w) (z : Book) (t : ℝ) : ‖w z t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (p.bound z t).1]
  exact (p.bound z t).2

theorem side_weight (a : MeasurableSet A) : Weight (side A) :=
  ⟨(measurable_const.indicator a).comp recovered_meas.snd.fst,side_range A⟩

theorem prior_weight (a : MeasurableSet A) (n : ℕ) :
    Weight (fun z t => side A z (prior n t)) := by
  have m : Measurable (fun p : Book × ℝ => (p.1, prior n p.2)) :=
    measurable_fst.prodMk ((prior_meas n).comp measurable_snd)
  refine ⟨?_,fun z t => side_range A z (prior n t)⟩
  have e : Function.uncurry (fun z t => side A z (prior n t)) =
      Function.uncurry (side A) ∘ (fun p : Book × ℝ => (p.1, prior n p.2)) :=
    funext fun _ => rfl
  rw [e]
  exact (side_weight a).meas.comp m

def integrate (w : Book → ℝ → ℝ) (g : Phase → ℝ) (z : Book) :=
  ∫ t in slab z, w z t * g (travel z t)

theorem integral_meas (p : Weight w) (m : Measurable g) : Measurable (integrate w g) := by
  let Z := (Prod.snd : Book × ℝ → ℝ) ⁻¹' Ioc 0 10 ∩ {q | q.2 ∈ lived q.1}
  have u : MeasurableSet Z := (measurable_snd measurableSet_Ioc).inter lived_meas
  let f := Z.indicator (fun q : Book × ℝ => w q.1 q.2 * g (recovered q))
  have a : Measurable f := (p.meas.mul (m.comp recovered_meas)).indicator u
  have e : integrate w g = fun z => ∫ t, f (z,t) := by
    funext z
    have j : MeasurableSet (slab z) := measurableSet_Ioc.inter measurableSet_Ioc
    rw [integrate,← integral_indicator j]
    rfl
  rw [e]
  exact (StronglyMeasurable.integral_prod_right (f:=fun z t => f (z,t))
    a.stronglyMeasurable).measurable

def total (g : Phase → ℝ) (z : Book) := ∫ t in lived z, ‖g (travel z t)‖

theorem integral_bound (p : Weight w)
    (m : IntegrableOn (fun t => g (travel z t)) (lived z)) :
    ‖integrate w g z‖ ≤ total g z := by
  have k := m.mono_set (inter_subset_right (s:=Ioc 0 10))
  have j := k.bdd_mul (p.path z).aestronglyMeasurable (ae_of_all _ (p.norm z))
  refine (norm_integral_le_integral_norm _).trans ((integral_mono j.norm k.norm ?_).trans ?_)
  · intro t
    dsimp only
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.norm _ _)
  exact integral_mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    (ae_of_all _ fun _ => norm_nonneg _) m.norm

theorem integral_limit {v : ℕ → Book → ℝ → ℝ} (p : ∀ n, Weight (v n))
    (m : Measurable g) (j : IntegrableOn (fun t => g (travel z t)) (lived z))
    (t : ∀ᵐ s ∂volume.restrict (slab z), Tendsto (fun n => v n z s) atTop (𝓝 (h z s))) :
    Tendsto (fun n => integrate (v n) g z) atTop (𝓝 (integrate h g z)) := by
  apply tendsto_integral_of_dominated_convergence (fun t => ‖g (travel z t)‖)
  · exact fun n => (((p n).path z).mul (m.comp (travel_meas z))).aestronglyMeasurable
  · exact (j.mono_set inter_subset_right).norm
  · intro n
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((p n).norm _ _)
  exact t.mono fun _ k => k.mul tendsto_const_nhds

end Rice
end Passage
end Magnetic
end Orbit
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
