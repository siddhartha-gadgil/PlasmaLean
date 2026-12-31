/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNewtonLocal

/-! # Extension by the identity off the complex neighborhood -/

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
variable {P : Angles → Angles} {ρ : Angles → ℂ} {X X₀ : ℂ → Angles}
  {Ω b b₀ σ m c e d : ℝ}

theorem Patch.congr {Q : Angles → Angles} {q : Angles → ℂ} {y : Angles}
    (h : Patch P ρ m y) (f : Q =ᶠ[𝓝 y] P) (g : q =ᶠ[𝓝 y] ρ) : Patch Q q m y := by
  have d : fderiv ℂ Q =ᶠ[𝓝 y] fderiv ℂ P := f.fderiv
  refine ⟨h.dp.congr_of_eventuallyEq f,h.ddp.congr_of_eventuallyEq d,h.dr.congr_of_eventuallyEq g,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · rw [g.eq_of_nhds]; exact h.nz
  · rw [g.eq_of_nhds,f.eq_of_nhds]; exact h.real
  · rw [d.eq_of_nhds]; exact h.first
  · rw [d.fderiv_eq]; exact h.second
  · rw [g.eq_of_nhds]; exact h.density
  · rw [g.eq_of_nhds]; exact h.reciprocal
  · rw [g.fderiv_eq]; exact h.change

theorem Annulus.extend {s : ℝ} {V : Set Angles} (a : Annulus V P ρ) (g : Uniform V P ρ X₀ Ω b₀ σ m s)
    (ps : 0 < σ) : ∃ Q q, EqOn Q P V ∧ Data Q q X₀ Ω b₀ σ m s := by
  classical
  let Q := fun y => if y ∈ V then P y else y
  let q := fun y => if y ∈ V then ρ y else 1
  have f (y : Angles) (hy : y ∈ V) : Q =ᶠ[𝓝 y] P :=
    (a.op.eventually_mem hy).mono fun _ h => ite_eq_left h
  have k (y : Angles) (hy : y ∈ V) : q =ᶠ[𝓝 y] ρ :=
    (a.op.eventually_mem hy).mono fun _ h => ite_eq_left h
  refine ⟨Q,q,fun y hy => (f y hy).eq_of_nhds,?_,?_,g.tangent,?_⟩
  · intro y
    by_cases h : y ∈ V
    · simp [Q,a.periodic,h,a.lift y h]
    · simp [Q,a.periodic,h]
  · intro y
    by_cases h : y ∈ V
    · simp [q,a.periodic,h,a.density y h]
    · simp [q,a.periodic,h]
  intro X b pb le x r
  obtain ⟨patch,s,tw,t,u,meet⟩ := g.bound X b pb le x.strip r
  have mem (z : ℂ) (hz : |z.im| < b) := (patch z hz _ (Metric.mem_ball_self ps)).1
  refine ⟨?_,?_,s,?_,t,u,((f _ (mem t (by simpa))).eq_of_nhds).trans meet⟩
  · intro z hz y hy
    obtain ⟨v,h⟩ := patch z hz y hy
    exact h.congr (f y v) (k y v)
  · intro z hz hy
    have v := mem z hz
    have v' := (patch (z+Ω) (by simpa) _ hy).1
    rw [(k _ v').eq_of_nhds,(k _ v).eq_of_nhds,(f _ v).fderiv_eq,(f _ v).eq_of_nhds]
    rw [(f _ v).eq_of_nhds] at v'
    exact a.area _ v v'
  · have eq : (fun t : ℝ => twist Q q X Ω t) = (fun t : ℝ => twist P ρ X Ω t) := by
      funext y
      have v := mem y (by simpa)
      rw [twist,twist,(f _ v).fderiv_eq,(k _ v).eq_of_nhds]
    rw [avg,coefficients,eq]
    exact tw


end NewtonAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
