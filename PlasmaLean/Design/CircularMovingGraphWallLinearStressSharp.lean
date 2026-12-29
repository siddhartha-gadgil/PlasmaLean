/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressExact

/-! # The exact all-time height estimate for the given wall constant -/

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

/-- The same constant as the weighted magnetic estimate on smooth states. -/
theorem magnetic_bound (x : s.V) :
    i.loadHalf (k.f x) + o.loadHalf (k.g x) ≤
      C * (‖r.strain.B₁ x‖^2 + ‖r.strain.B₂ x‖^2 + ‖r.strain.B₃ x‖^2) := by
  refine pass_to_domain u s r.normal (Φ := fun y : s.V => C *
    (‖r.strain.B₁ y‖^2 + ‖r.strain.B₂ y‖^2 + ‖r.strain.B₃ y‖^2)) (by fun_prop) ?_ k x
  intro a
  obtain ⟨Z,d⟩ := (valid a).launch u.ref.oo u.wall.op (by rw [u.outer]; exact u.gap)
  rw [r.strain.eq₁,r.strain.eq₂,r.strain.eq₃,mag_norm i o Ψ v u]
  exact (magnetic_estimate u a d).1

include r in
/-- Twice the potential energy bounds the squared half norm with factor 2Cμ. -/
theorem sharp (pg : 0 ≤ γ) (x : s.V) :
    i.loadHalf (k.f x) + o.loadHalf (k.g x) ≤
      2*C*μ*(‖x‖^2 - ‖s.j x‖^2) := by
  refine pass_to_domain u s r.normal (Φ := fun y : s.V =>
    2*C*μ*(‖y‖^2-‖s.j y‖^2)) (by fun_prop) ?_ k x
  intro a
  rw [s.norm_sq,s.lift,one_mul,add_sub_cancel_right,action_eq]
  have h := ((u.stable _ _ _ _ (valid a)).2 _ (least u a) γ pg).2.2.1
  refine h.trans_eq ?_
  ring!

/-- Uniform over the full two-sided weak group, with the actual kinetic
energy subtracted, for every positive pair of mass densities. -/
theorem sharp_time (pg : 0 ≤ γ) (z : s.V × Dilation.KineticSpace v) (t : ℝ) :
    let y := r.flow.run t z
    i.loadHalf (k.f y.1) + o.loadHalf (k.g y.1) ≤
      2*C*μ*(energy u s z - ‖y.2‖^2) := by
  dsimp only
  refine (sharp u s r k pg _).trans_eq ?_
  rw [← r.conservation z t,energy,add_sub_cancel_left]

/-- Every single device with positive plasma parameters admits the exact
bound for all choices of the two densities and the adiabatic exponent. -/
theorem sharp_dynamic (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) :
    ∀ γ ρ σ : ℝ, 0 < γ → 0 < ρ → 0 < σ →
    ∃ (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)
      (r : Evolution u s) (k : Audit.Labels u s), ∀ (z : s.V × Dilation.KineticSpace v) (t : ℝ),
      let y := r.flow.run t z
      i.loadHalf (k.f y.1) + o.loadHalf (k.g y.1) ≤
        2*C*μ*(energy u s z - ‖y.2‖^2) := by
  intro γ ρ σ pg hr hs
  obtain ⟨s,⟨r⟩⟩ := dynamic u pm pp pq γ ρ σ pg hr hs
  obtain ⟨k⟩ := labels_exist u s pm pg
  exact ⟨s,r,k,sharp_time u s r k pg.le⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
