/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnTimeDual

/-! # Absolute continuity in time of every smooth planar moment -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {T e L C D : ℝ} {P : Parameters} {d : Calibrated}
    {ν : Fin 6 → Space → ℝ} {E B : ℝ × ℝ → Space} {u₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {f : Species.Momentum → ℝ} {ψ : ℝ → ℝ}

def state (L : ℝ) (g : Fin 6 → ℝ × ℝ → Space → ℝ) (f : Species.Momentum → ℝ)
    (ψ : ℝ → ℝ) (z : ℝ × ℝ) := integralTest f (cellsOf L g z) * ψ z.2

def start (u₀ : ℝ → Cell) (f : Species.Momentum → ℝ) (ψ : ℝ → ℝ) :=
  ∫ x, integralTest f (u₀ x) * ψ x

def drift (e L : ℝ) (d : Calibrated) (P : Parameters) (ν : Fin 6 → Space → ℝ)
    (E B : ℝ × ℝ → Space) (g : Fin 6 → ℝ × ℝ → Space → ℝ)
    (f : Species.Momentum → ℝ) (ψ : ℝ → ℝ) (z : ℝ × ℝ) :=
  let u := cellsOf L g z
  integralTest (fun y => Kinetic.velocity y 2 * f y) u * deriv ψ z.2 +
    (integralTest (Kinetic.action e (E z) (B z) ν f) u +
      Kinetic.sourceMoment d P f u) * ψ z.2

theorem dual (w : Kinetic.Tested T e L d P ν E B u₀ g)
    (hf : Kinetic.Probe f) (s : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) :
    Dual T (start u₀ f ψ) (state L g f ψ) (drift e L d P ν E B g f ψ) := by
  intro a q c l h
  have ca : Continuous a := continuous_iff_continuousAt.mpr fun t => (l t).continuousAt
  let φ (t x : ℝ) := ψ x * a t
  let m (t x : ℝ) := ψ x * (-q t)
  let n (t x : ℝ) := deriv ψ x * a t
  have v : Line.Partials φ m n := by
    refine ⟨fun t x => ⟨(l t).const_mul _,((s.differentiable one_ne_zero x).hasDerivAt).mul_const _⟩,
      (s.continuous.comp continuous_snd).mul (c.neg.comp continuous_fst),
      ((s.continuous_deriv (by simp)).comp continuous_snd).mul (ca.comp continuous_fst)⟩
  have j : Line.Window T φ := by
    obtain ⟨R,u⟩ := k.isBounded.subset_closedBall (0:ℝ)
    refine ⟨R,fun t _ x hx => ?_⟩
    have z : ψ x = 0 := not_ne_iff.mp fun i => hx.not_ge (by
      simpa [mem_closedBall] using u (subset_tsupport _ i))
    simp only [φ,z,zero_mul]
  have b := w f hf φ m n v j (by simp [φ,h])
  have eq : (fun z => state L g f ψ z * q z.1 - drift e L d P ν E B g f ψ z * a z.1) =
      fun z => -Kinetic.transport f e (E z) (B z) ν (cellsOf L g z)
        (φ z.1 z.2) (m z.1 z.2) (n z.1 z.2) -
        Kinetic.sourceMoment d P f (cellsOf L g z) * φ z.1 z.2 := by
    funext z
    simp only [Kinetic.transport,state,drift,φ,m,n]
    ring
  rw [eq]
  refine ⟨b.kinetic.sub b.source,?_⟩
  rw [integral_sub b.kinetic b.source,b.eq,add_sub_cancel_right,start,← integral_mul_const]
  simp only [φ,mul_assoc]

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
