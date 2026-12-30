/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceWindowWave
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageAverage

/-! # Even velocity response at the interval diffusion length -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Rel.Mild Mild.Pulse.Spatial Cuts
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open scoped Classical Interval
open Bath.Burn.Retain

namespace Orbit.Magnetic.Passage

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4} {P : Measure Book}
    {u v : Jet Phase} {z : Book} {g : Phase → ℝ} {h χ : Space → ℝ} {C : ℝ}
open Resolved.Maximal


variable {B : Space → Space} {k : Collar B} {m : Mask k} {r : Patch k U}
    {ℓ V t a M L : ℝ} {s : Phase}

open Rapid
namespace IntervalTest
variable {Δ : ℝ}

variable {ψ : ℝ → ℝ}

def displayed (r₀ : Patch k U) (i : Fin 4) (ℓ t Δ : ℝ) (ψ : ℝ → ℝ)
    (s : Gross.Tree.Kinetic.State) : ℝ :=
  let z := ℓ⁻¹ • s.2.1
  let p := s.2.2
  let g := r₀.m.localize k.h
  let n := Rapid.normal r₀.m
  r₀.η z * deriv ψ (g z) * Real.cos ((frequencyAt ℓ t Δ)*g z) *
    (t * Rapid.weight i t p * ⟪p,n z⟫ * ⟪SI.speed i p,n z⟫) / (ℓ*order t Δ)

def sensed (r : Patch k U) (y : SI.System W) (i : Fin 4) (ℓ t Δ : ℝ) (ψ : ℝ → ℝ) :=
  flow i (gateAt ψ (r.m.localize k.h) ℓ) (signal r y i ℓ t Δ)

theorem sensed_even (y : SI.System W) (i : Fin 4) (p x : Space) (b : ContDiff ℝ ∞ ψ)
    (c : Smooth k) (r : Patch k U) (l : 0 < ℓ) (q : Scale t Δ) (v : ℝ) :
    sensed r y i ℓ t Δ ψ (v,x,p) + sensed r y i ℓ t Δ ψ (v,x,-p) =
      2 * displayed r i ℓ t Δ ψ (v,x,p) := by
  have w := Rapid.radial i t (-p) p (by rw [norm_neg])
  have f (x : Space) : height r.m ℓ x = r.m.localize k.h (ℓ⁻¹ • x) := rfl
  simp only [sensed,flow,signal_value,gate_scale _ c _ _ _ b,w,speed_reflect,displayed,
    f,vector,inner_neg_left,real_inner_smul_right]
  have h := q.positive
  unfold frequencyAt
  field_simp
  ring

theorem reflected (y : SI.System W) (i : Fin 4) (b : ContDiff ℝ ∞ ψ)
    (c : Smooth k) (r : Patch k U) (l : 0 < ℓ) (q : Scale t Δ)
    {A : Set Space} (o : ∀ x, ℓ⁻¹ • x ∈ tsupport r.η → x ∈ A) (s : Phase) :
    sensed r y i ℓ t Δ ψ s + sensed r y i ℓ t Δ ψ (reflect A s) =
      2 * displayed r i ℓ t Δ ψ s := by
  by_cases j : s.2.1 ∈ A
  · rw [reflect,ite_eq_left j]
    exact sensed_even y i _ _ b c r l q _
  have e : r.η (ℓ⁻¹ • s.2.1) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun m => j (o _ m))
  simp [sensed,flow,signal_value,reflect,j,e,displayed]

theorem sensed_int (d : Cuts.Regular D) (y : SI.System W)
    (i : Fin 4) (b : ContDiff ℝ ∞ ψ) (p : ∀ z, ψ z ∈ Icc (0:ℝ) 1)
    (c : Smooth k) (r : Patch k U) (ℓ : ℝ) (q : Scale t Δ) :
    Integrable (sensed r y i ℓ t Δ ψ) (occupied D y i 0 10) :=
  (flow_int d (signal_mem r c y i ℓ (one_pos.trans_le q.strength)) (b.comp (smooth_height r.m c ℓ))
    (fun _ => p _)).2

end IntervalTest
end Orbit.Magnetic.Passage
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
