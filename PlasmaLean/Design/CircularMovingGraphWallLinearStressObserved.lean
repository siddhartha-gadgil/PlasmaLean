/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressCauchy
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressPhysical
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressSharp

/-! # Pressure, energy and height estimates for the distributional Cauchy problem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable (r : Evolution u s) (k : Audit.Labels u s)

/-- Linearized pressure in one plasma region. -/
def variation {L : Set Space} (γ p : ℝ) (d : L2box L ℝ) : L2box L ℝ :=
  (-(γ*p)) • d

theorem variation_norm {L : Set Space} (pg : 0 < γ) (pp : 0 < p) (d : L2box L ℝ) :
    ‖variation γ p d‖^2 / (γ*p) = γ*p*‖d‖^2 := by
  have h := mul_pos pg pp
  rw [variation,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,div_eq_iff h.ne']
  ring

/-- All observations pertain to the same trajectory and the same normal
labels. In the pressure law the temporal average of the displacement has
an L² row divergence of stress, even when the individual states need not. -/
structure Observed (x : s.V) (w : Dilation.KineticSpace v) (f : ℝ → s.V) : Prop where
  group : ∀ t, r.flow.run t (x,w) = (f t,deriv (s.j ∘ f) t)
  weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → Tested s.j f φ
  conserved : ∀ t, energy u s (f t,deriv (s.j ∘ f) t) = energy u s (x,w)
  volume : ∀ t,
    ‖deriv (s.j ∘ f) t‖^2 + ((2*μ)⁻¹ *
      (‖r.strain.B₁ (f t)‖^2 + ‖r.strain.B₂ (f t)‖^2 + ‖r.strain.B₃ (f t)‖^2) +
      (‖variation γ p (r.strain.d₁ (f t))‖^2 / (γ*p) +
        ‖variation γ q (r.strain.d₂ (f t))‖^2 / (γ*q))) ≤ energy u s (x,w)
  surface : ∀ t,
    i.loadHalf (k.f (f t)) + o.loadHalf (k.g (f t)) ≤
      2*C*μ*(energy u s (x,w) - ‖deriv (s.j ∘ f) t‖^2)
  stress : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
    TensorTraces u s r.strain k (average φ f) (-s.j (average (deriv (deriv φ)) f))

/-- Starting with only the scalar weak equation in time yields every bound. -/
theorem observe (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    {x : s.V} {w : Dilation.KineticSpace v} {f : ℝ → s.V} (h : Weak s.j x w f) :
    Observed u s r k x w f := by
  have a := (weak_iff r.flow).mp h
  refine ⟨a,fun _ => twice h,?_,?_,?_,
    fun _ => time_tensors u s r.strain k pm pp pq pg hr hs (converse h)⟩
  · intro t
    rw [← a]
    exact r.conservation _ _
  · intro t
    have b := r.volume (x,w) t
    rw [a] at b
    rw [variation_norm pg pp,variation_norm pg pq]
    exact b
  intro t
  have b := sharp_time u s r k pg.le (x,w) t
  rw [a] at b
  exact b

/-- The common wall permits every positive pair of reference densities.
Its intrinsic form domain, global Cauchy solution and observable bounds
are simultaneous, with the original wall constant. -/
theorem linear (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) :
    ∀ γ ρ σ : ℝ, 0 < γ → 0 < ρ → 0 < σ →
    ∃ (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)
      (r : Evolution u s) (k : Audit.Labels u s),
      range s.j = {w | Intrinsic v i o Ψ ρ σ w} ∧
      ∀ (x : s.V) (w : Dilation.KineticSpace v),
        (∃! f : ℝ → s.V, Weak s.j x w f) ∧
        ∀ f, Weak s.j x w f → Observed u s r k x w f := by
  intro γ ρ σ pg hr hs
  obtain ⟨s,⟨r⟩⟩ := dynamic u pm pp pq γ ρ σ pg hr hs
  obtain ⟨k⟩ := labels_exist u s pm pg
  refine ⟨s,r,k,intrinsic_domain u s pm pp pq pg hr hs,fun x w => ?_⟩
  exact ⟨cauchy r.flow x w,fun _ => observe u s r k pm pp pq pg hr hs⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
