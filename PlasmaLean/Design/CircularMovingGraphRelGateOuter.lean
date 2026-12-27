/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateBound
public import PlasmaLean.Design.CircularMovingGraphRelGatePulse

/-! # The outer measurement is exact on the occupied momentum ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

open RelJump Rel.Transfer
open Kernel.Local.Reaction (Parameters)

variable {q : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < masses i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}


variable (s : Sensors) (b : Calibrated) (B : Parameters)
    {src : Source q T (B.loss+Sensors.shift B) M N P
      (combined B (s.theta b) (s.gain b B))}
    (r : Pulse src h masses pm k p D δ R x₀ u₀ u f)


include r

/-- Identity through the actual electric growth envelope suffices. -/
theorem outer_exact {l F : ℝ} (ht : l ∈ Icc 0 T)
    (one : ∀ x, ‖x‖ ≤ F → s.v.χ x = 1)
    (d : P + (∫ t in (0:ℝ)..l, ‖q‖ * ‖observedE k p u t‖) ≤ F) :
    ∀ᵐ x, ∀ᵐ y ∂Species.μ, s.v.χ y.2 * atPoint (f l) x y = atPoint (f l) x y := by
  filter_upwards [Measure.ae_ae_of_ae_prod (r.location l ht).2,
    RelFiber.curry_ae ENNReal.one_ne_top (f l)] with x h c
  filter_upwards [c,h] with y j w
  unfold atPoint
  rw [j]
  by_cases a : ‖y.2‖ ≤ F
  · rw [one _ a,one_mul]
  have z := w (fun e => a ((mem_closedBall_zero_iff.mp e).trans d))
  rw [z,mul_zero]

theorem outer_all {l F : ℝ} (ht : l ∈ Icc 0 T)
    (cap : ∀ t ∈ Icc 0 T, M+t*N ≤ s.v.M)
    (one : ∀ x, ‖x‖ ≤ F → s.v.χ x = 1)
    (d : P + T * acceleration k q x₀ u₀ ≤ F) :
    ∀ᵐ x, ∀ᵐ y ∂Species.μ, s.v.χ y.2 * atPoint (f l) x y = atPoint (f l) x y :=
  r.outer_exact s b B ht one ((add_le_add_right (r.envelope_bound s b B cap ht) _).trans d)

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
