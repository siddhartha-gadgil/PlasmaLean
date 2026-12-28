/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeGeneratorPositive

/-! # Linearity of the angular generator on signed test differences -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {N : ℕ → FiniteMeasure Code} {Q : FiniteMeasure Code}
    {a : Schedule} {L : Filter ℕ}
variable {R : Measure (Tree.Path D)}
variable {φ ψ : Space → ℝ} {r s : ℝ}
variable {θ : Space → ℝ}

theorem angular_sub (g : ContDiff ℝ ∞ ψ) (a : ContDiff ℝ ∞ θ) (p : Space) :
    Bath.AngleTest.lap (ψ-θ) p = Bath.AngleTest.lap ψ p - Bath.AngleTest.lap θ p := by
  unfold Bath.AngleTest.lap
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let F := Bath.AngleTest.curve ψ j p
  let G := Bath.AngleTest.curve θ j p
  have b : ContDiff ℝ (1+1) F := Bath.AngleTest.smooth (g.of_le (by simp)) j p
  have c : ContDiff ℝ (1+1) G := Bath.AngleTest.smooth (a.of_le (by simp)) j p
  have k : deriv (F-G) = deriv F - deriv G :=
    funext fun s => deriv_sub (b.differentiable (by simp) s) (c.differentiable (by simp) s)
  change deriv (deriv (F-G)) 0 = _
  rw [k]
  exact deriv_sub (b.deriv'.differentiable (by simp) _) (c.deriv'.differentiable (by simp) _)

theorem generator_sub (y : SI.System W) (i : Fin 4) (φ : Space → ℝ)
    (g : ContDiff ℝ ∞ ψ) (a : ContDiff ℝ ∞ θ) (t : ℝ) (z : PairSpace) :
    generator y i φ (ψ-θ) t z = generator y i φ ψ t z - generator y i φ θ t z := by
  have q := fderiv_sub (g.differentiable (by simp) z.2) (a.differentiable (by simp) z.2)
  simp only [generator,y.scattering,angular_sub g a,q,Pi.sub_apply]
  rw [sub_apply]
  ring

theorem CadlagHistories.reward_sub (p : CadlagHistories D y i 1 R) (d : Regular D)
    (f : Continuous φ) (g : ContDiff ℝ ∞ ψ) (a : ContDiff ℝ ∞ θ) (k : t ∈ I) :
    reward R i φ (ψ-θ) t = reward R i φ ψ t - reward R i φ θ t := by
  unfold reward
  rw [← integral_sub (p.reward_integrable d f g k) (p.reward_integrable d f a k)]
  apply integral_congr_ae
  filter_upwards with u
  simp only [pairRead,Pi.sub_apply,mul_sub]

theorem CadlagHistories.rate_sub (p : CadlagHistories D y i 1 R) (d : Regular D)
    (f : ContDiff ℝ ∞ φ) (g : ContDiff ℝ ∞ ψ) (a : ContDiff ℝ ∞ θ) (k : t ∈ I) :
    rate R y i φ (ψ-θ) t = rate R y i φ ψ t - rate R y i φ θ t := by
  have w : drift R y i φ (ψ-θ) t = drift R y i φ ψ t - drift R y i φ θ t := by
    unfold drift
    rw [← integral_sub (p.operator_eq d f g k).1 (p.operator_eq d f a k).1]
    exact integral_congr_ae (ae_of_all _ fun _ => generator_sub y i φ g a t _)
  have b : injected D y i φ (ψ-θ) t = injected D y i φ ψ t - injected D y i φ θ t := by
    unfold injected
    rw [← integral_sub (reaction_integrable d y i f.continuous g.continuous t)
      (reaction_integrable d y i f.continuous a.continuous t)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [reaction,part,Pi.sub_apply,sub_mul,mul_sub]
  rw [rate,rate,rate,w,b]
  ring


end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
