/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterPotentialPath

/-! # Positive shape energy for motions with a moving center -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d e : ℝ × Space} {c : Space}


variable (a : Comparison (core v.S v.w) W R φ f N)
include u a

theorem wall_motion (t : ℝ) :
    WallMotion i o Ψ W (component Ψ i (f t)) (component Ψ o (f t))
      (lift φ (f t)) (lift φ (f t)) (lift φ (f t)) := by
  have c := (a.smooth_lift t).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  have e (x : Space) (hx : x ∈ closure (core v.S v.w)) :
      lift φ (f t) x = change (f t) x := by
    rw [lift,Pi.smul_apply',a.cut.core hx,Pi.one_apply,one_smul]
  have g (x : Plane) : lift φ (f t) (movedPoint Ψ i x) = change (f t) (movedPoint Ψ i x) :=
    e _ (by rw [u.first]; exact subset_closure (v.nested
      (frontier_subset_closure ((Faces.first u).subset (mem_range_self x)))))
  have j (x : Plane) : lift φ (f t) (movedPoint Ψ o x) = change (f t) (movedPoint Ψ o x) :=
    e _ (by rw [u.last]; exact frontier_subset_closure ((Faces.last u).subset (mem_range_self x)))
  exact ⟨c,c,c,a.support t,fun x => by rw [g,component],fun x => by rw [g,component],
    fun x => by rw [j,component],fun x => by rw [j,component]⟩

theorem lower (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q) (pg : 1 < γ) :
    ∃ δ > (0:ℝ), ∃ m > (0:ℝ), ∀ t, ‖f t‖ < δ →
      m * ‖f t‖^2 ≤ potential v H W μ p q γ R f t - potential v H W μ p q γ R f 0 := by
  obtain ⟨L,c⟩ := (compatible u).exists
  obtain ⟨m,b,q₀⟩ := coercive v.dom.outer u.reg u.last
  have h : ∀ᶠ s in 𝓝 (0:ℝ), 2*(2+L) * (N*s) < 1/4 :=
    (continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have j : ∀ᶠ s in 𝓝 (0:ℝ), weight v W * (cubic L * N^3) * s < m/2 :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos b))
  have r : ∀ᶠ s in 𝓝 (0:ℝ), N*s < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨δ,d,e⟩ := Metric.mem_nhds_iff.mp (h.and (j.and r))
  refine ⟨δ,d,m/2,half_pos b,?_⟩
  intro t ht
  obtain ⟨k,l,n⟩ := e (show ‖f t‖ ∈ ball (0:ℝ) δ by simpa [mem_ball] using ht)
  obtain ⟨y,s,w⟩ := realize u a t γ
  have mot := wall_motion u a t
  have z := summed u mot (a.smooth_lift t) (a.bound t) (a.charts t).pos y
    (by norm_num) c n.le k.le
  have p₁ := (y.estimate u mot).1
  have p₂ := weightedRow_nonneg i (component Ψ i (f t))
  have p₃ := q₀ (f t)
  unfold cost at p₃
  have p₄ : weight v W * (cubic L * (N * ‖f t‖)^3) ≤ m/2 * ‖f t‖^2 := by
    rw [show weight v W * (cubic L * (N * ‖f t‖)^3) =
      weight v W * (cubic L * N^3) * ‖f t‖ * ‖f t‖^2 by ring]
    exact mul_le_mul_of_nonneg_right l.le (sq_nonneg _)
  have p₅ := mul_nonneg (measureReal_nonneg (μ:=volume) (s:=core v.S v.w))
    (heat_nonneg (mul_nonneg pm p₀) pg (pow_pos (a.scale t) 3) zero_le_one)
  have p₆ := mul_nonneg (measureReal_nonneg (μ:=volume) (s:=core v.R v.z))
    (mul_nonneg (mul_nonneg pm (sub_nonneg.mpr pq))
      (le_trans (by positivity) (thermal_bound (a.scale t))))
  linarith only [p₁,p₂,p₃,p₄,p₅,p₆,z,s,w]

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
