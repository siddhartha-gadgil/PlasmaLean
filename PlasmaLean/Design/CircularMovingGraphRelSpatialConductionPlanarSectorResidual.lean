/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorAgreement

/-! # Measured normal-column differences have zero quadratic coefficient -/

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


variable {H' : ℝ → Space}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {s : Realization T e M P D Z L d par angle H' l r₀}

variable {F G : ℕ → ℝ → ℝ} {K : ℝ}

private theorem paired_trace_limit
    (u : NormalLimit T R C F r) (v : NormalLimit T R C G s)
    (a : Launch l L) (b : Launch r₀ L) (ten : T ≤ 10)
    (p : ∀ n, IntegrableOn (F n) (Ioc 0 T))
    (q : ∀ n, IntegrableOn (G n) (Ioc 0 T)) :
    Tendsto (fun n => ∫ t in Ioc 0 T,
      |F n t - G n t - (normalTrace r t - normalTrace s t)|) atTop (𝓝 0) := by
  have k := u.limit.add v.limit
  rw [add_zero] at k
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ k
  intro n
  let f := normalSignal e L (linePhase r.b r.g)
  let g := normalSignal e L (linePhase s.b s.g)
  have m := ((p n).sub (normal_signal_integrable r)).abs
  have j := ((q n).sub (normal_signal_integrable s)).abs
  simp only [Pi.sub_apply] at m j
  rw [← integral_add m j]
  apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (m.add j)
  filter_upwards [normal_trace_law r a b u.unchanged ten,normal_trace_law s a b v.unchanged ten]
    with t x y
  change f t = _ at x
  change g t = _ at y
  rw [← x,← y,show F n t - G n t - (f t-g t) = (F n t-f t)-(G n t-g t) by ring]
  exact abs_sub _ _

/-- The residual subtracts a reference patch of the very same run.
In particular one needs no choice of limiting representatives to carry
out the subtraction or the angular integral. -/
theorem NormalLimit.difference
    (u : NormalLimit T R C F r) (v : NormalLimit T R C G s)
    (m : CommonExterior r s) (a : Launch l L) (b : Launch r₀ L)
    (law : ∀ i, ∃ α : ℝ, 0 ≤ α ∧ ∀ t, 0 < t → angle i t = α/t^3)
    (pz : 0 < Z) (ten : T ≤ 10)
    (bound : ∀ h ∈ Icc (0:ℝ) T, |normalTrace r h - normalTrace s h| ≤ K*h^2)
    (p : ∀ n, IntegrableOn (F n) (Ioc 0 T))
    (q : ∀ n, IntegrableOn (G n) (Ioc 0 T)) :
    Reading T K 0 (fun n t => F n t - G n t) (fun t => normalTrace r t - normalTrace s t) :=
  ⟨fun n => (p n).sub (q n),
    (normal_trace_cont r a b).sub (normal_trace_cont s a b),bound,
    paired_trace_limit u v a b ten p q,
    m.normal_agreement u.unchanged v.unchanged a b law pz ten⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
