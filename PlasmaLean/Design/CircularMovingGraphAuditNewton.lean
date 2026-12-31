/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonImprove
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonExtension

/-! # One analytic Newton step under the local hypotheses of the section lemma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open RotationSeries

namespace NewtonAudit

theorem Annulus.correction {V : Set Angles} {P : Angles → Angles}
    {ρ : Angles → ℂ} {X₀ X : ℂ → Angles} {Ω b₀ b d e σ m c s α : ℝ}
    (a : Annulus V P ρ) (ps : 0 < σ) (unit : σ ≤ 1) (pm : 1 ≤ m) (pc : 0 < c)
    (hs : 0 < s) (us : s ≤ 1) (pa : 0 < α) (ra : α ≤ d)
    (g : Uniform V P ρ X₀ Ω b₀ σ m s) (st : SmallTwist P X b σ m s)
    (freq : Inversion Ω (s*c) d α) (le : b ≤ b₀) (x : StripCurve X b)
    (near : Near X X₀ b σ) (p : 0 < d) (u : d ≤ 1) (w : d < b/4)
    (pe : 0 ≤ e) (sm : e ≤ σ/(2*constant m c)*(α^4*d))
    (err : ∀ z : ℂ, |z.im| < b → ‖P (X z) - X (z+Ω)‖ ≤ s*e) :
    ∃ Y : ℂ → Angles, StripCurve Y (b-4*d) ∧ Near Y X₀ (b-4*d) (2*σ) ∧
      ∀ z : ℂ, |z.im| < b-4*d → Y z ∈ V ∧
        ‖Y z - X z‖ ≤ constant m c*e/α^4 ∧
        ‖deriv Y z - deriv X z‖ ≤ constant m c*e/α^4/d ∧
        ‖P (Y z) - Y (z+Ω)‖ ≤ s*(constant m c*e^2/α^8) := by
  have pb : 0 < b := by linarith
  obtain ⟨Q,q,agree,data⟩ := a.extend g ps
  obtain ⟨Z,cz,same⟩ := x.extend pb
  obtain ⟨i,j,pi,pj,sub,bounds⟩ := near
  have hz : Near Z X₀ b σ := by
    refine ⟨i,j,pi,pj,sub,?_⟩
    intro z h
    rw [(same z h).1,(same z h).2]
    exact bounds z h
  have inc := (g.bound X b pb le x ⟨i,j,pi,pj,by linarith,bounds⟩).1
  have eq (z : ℂ) (h : |z.im| < b) : ‖Q (Z z) - Z (z+Ω)‖ ≤ s*e := by
    rw [(same z h).1,(same (z+Ω) (by simpa)).1,agree (inc z h _ (Metric.mem_ball_self ps)).1]
    exact err z h
  have local_eq {y} (hy : y ∈ V) : Q =ᶠ[𝓝 y] P :=
    (a.op.eventually_mem hy).mono fun _ h => agree h
  have st' : SmallTwist Q Z b σ m s := by
    constructor
    · intro z h
      rw [(same z h).1,(local_eq (inc z h _ (Metric.mem_ball_self ps)).1).fderiv_eq]
      exact st.shear z h
    intro z h y hy
    rw [(same z h).1] at hy
    have he : fderiv ℂ Q =ᶠ[𝓝 y] fderiv ℂ P := (local_eq (inc z h y hy).1).fderiv
    rw [he.fderiv_eq]
    exact st.second z h y hy
  obtain ⟨Y,y,close,bd⟩ := improve_at hs us pa ra ps unit pm pc data st' freq le cz hz p u w pe sm eq
  refine ⟨Y,y.strip,close,?_⟩
  intro z h
  have v := ((g.bound Y _ (by linarith) (by linarith) y.strip close).1 z h _
    (Metric.mem_ball_self ps)).1
  have bnd := bd z h
  obtain ⟨e₁,e₂⟩ := same z (by linarith)
  rw [e₁,e₂,agree v] at bnd
  exact ⟨v,bnd⟩

/-- Uniform constants for all angles with the given small-divisor bound.
Only the two derivative bounds for the return map are used. No bound on
the nonperiodic lift of the return is needed. -/
theorem newton (σ m c : ℝ) (ps : 0 < σ) (unit : σ ≤ 1) (pm : 1 ≤ m) (pc : 0 < c) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧
    ∀ {V : Set Angles} {P : Angles → Angles} {ρ : Angles → ℂ} {X₀ X : ℂ → Angles}
      {Ω b₀ b d e : ℝ},
      Annulus V P ρ → Uniform V P ρ X₀ Ω b₀ σ m → Divisors Ω c →
      b ≤ b₀ → StripCurve X b → Near X X₀ b σ → 0 < d → d ≤ 1 → d < b/4 →
      0 ≤ e → e ≤ ε*d^5 → (∀ z : ℂ, |z.im| < b → ‖P (X z) - X (z+Ω)‖ ≤ e) →
      ∃ Y : ℂ → Angles, StripCurve Y (b-4*d) ∧ Near Y X₀ (b-4*d) (2*σ) ∧
        ∀ z : ℂ, |z.im| < b-4*d → Y z ∈ V ∧
          ‖Y z - X z‖ ≤ C*e/d^4 ∧ ‖deriv Y z - deriv X z‖ ≤ C*e/d^5 ∧
          ‖P (Y z) - Y (z+Ω)‖ ≤ C*e^2/d^8 := by
  have h := constant_one m c
  refine ⟨σ/(2*constant m c),constant m c,by positivity,h,?_⟩
  intro V P ρ X₀ X Ω b₀ b d e a g freq le x near p u w pe sm err
  have tw : SmallTwist P X b σ m 1 := unit_twist (ρ := ρ) ps (fun z hz y hy =>
    ((g.bound X b (by linarith) le x (by
      obtain ⟨u',v',a₁,a₂,a₃,a₄⟩ := near
      exact ⟨_,_,a₁,a₂,by linarith,a₄⟩)).1 z hz y hy).2)
  have inv : Inversion Ω (1*c) d d := by rw [one_mul]; exact freq.inversion pc p u
  simpa only [one_mul,div_div,← pow_succ] using
    a.correction ps unit pm pc zero_lt_one le_rfl p le_rfl g tw inv le x near p u w pe
      (by simpa only [← pow_succ] using sm) (fun z hz => by simpa using err z hz)

end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
