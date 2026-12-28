/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorRealize

/-! # Integrated excess above a linear current bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}


variable {B K : ℝ} {f k : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

/-- Positive part of the scalar excess. In particular this does not
require a pointwise limit of the approximating current. -/
def excessAt (B t v : ℝ) := max (|v| - B*t) 0

theorem excess_nonneg (B t v : ℝ) : 0 ≤ excessAt B t v := le_max_right _ _

theorem excess_upper {v t q : ℝ} (a : |v| ≤ B*t + q) (n : 0 ≤ q) :
    excessAt B t v ≤ q := max_le (by linarith) n

theorem excess_covers (B t v : ℝ) : |v| ≤ B*t + excessAt B t v := by
  have h : |v| - B*t ≤ excessAt B t v := le_max_left _ _
  linarith

theorem excess_int (h : IntegrableOn g (Ioc 0 T)) (B : ℝ) :
    IntegrableOn (fun t => excessAt B t (g t)) (Ioc 0 T) := by
  have l : IntegrableOn (fun t => B*t) (Ioc (0:ℝ) T) :=
    (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact (h.abs.sub l).sup (integrable_const (0:ℝ))

/-- Vanishing time-integrated excess above a given linear envelope. -/
structure LinearEnvelope (T B : ℝ) (f : ℕ → ℝ → ℝ) : Prop where
  finite : ∀ n, IntegrableOn (f n) (Ioc 0 T)
  excess : Tendsto (fun n => ∫ t in Ioc 0 T, excessAt B t (f n t)) atTop (𝓝 0)

theorem linear_envelope (a : ∀ n, IntegrableOn (f n) (Ioc 0 T))
    (j : IntegrableOn g (Ioc 0 T))
    (b : ∀ t ∈ Icc 0 T, |g t| ≤ B*t)
    (l : Tendsto (fun n => ∫ t in Ioc 0 T, |f n t-g t|) atTop (𝓝 0)) :
    LinearEnvelope T B f := by
  refine ⟨a,squeeze_zero (fun _ => integral_nonneg fun _ => excess_nonneg _ _ _) ?_ l⟩
  intro n
  refine integral_mono_ae (excess_int (a n) B) ((a n).sub j).abs ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine excess_upper ?_ (abs_nonneg _)
  linarith [abs_sub_abs_le_abs_sub (f n t) (g t),b _ (Ioc_subset_Icc_self ht)]

namespace LinearEnvelope

theorem enlarge (a : LinearEnvelope T B f) (h : B ≤ K) : LinearEnvelope T K f := by
  refine ⟨a.finite,squeeze_zero (fun _ => integral_nonneg fun _ => excess_nonneg _ _ _) ?_ a.excess⟩
  intro n
  refine integral_mono_ae (excess_int (a.finite n) K) (excess_int (a.finite n) B) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_right h ht.1.le) _) le_rfl

theorem add (a : LinearEnvelope T B f) (b : LinearEnvelope T K k) :
    LinearEnvelope T (B+K) (fun n t => f n t + k n t) := by
  have l := a.excess.add b.excess
  rw [add_zero] at l
  refine ⟨fun n => (a.finite n).add (b.finite n),
    squeeze_zero (fun _ => integral_nonneg fun _ => excess_nonneg _ _ _) ?_ l⟩
  intro n
  have i := excess_int (a.finite n) B
  have j := excess_int (b.finite n) K
  rw [← integral_add i j]
  refine integral_mono (excess_int ((a.finite n).add (b.finite n)) (B+K)) (i.add j) ?_
  intro t
  refine excess_upper ?_ (add_nonneg (excess_nonneg _ _ _) (excess_nonneg _ _ _))
  linarith [abs_add_le (f n t) (k n t),excess_covers B t (f n t),excess_covers K t (k n t)]

end LinearEnvelope

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
