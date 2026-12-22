/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallAnalyticAccumulation

/-! # Analyticity of the centered area primitive -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Picard Filter Topology

theorem primitive_analytic {ρ : Plane → ℝ} {x : ℝ} (a : AnalyticAt ℝ ρ (x,0)) :
    AnalyticAt ℝ (primitive ρ (fun _ => 0)) (x,0) := by
  let L : Plane →ₗ[ℝ] C(I,Plane) := {
    toFun := fun q => ⟨fun t => (q.1,q.2*t),by fun_prop⟩
    map_add' := by
      intro p q
      ext t <;> simp [add_mul]
    map_smul' := by
      intro c p
      ext t <;> simp [mul_assoc] }
  let U := LinearMap.toContinuousLinearMap L
  have e : U (x,0) = ContinuousMap.const I (x,0) := by
    apply ContinuousMap.ext
    intro t
    change ((x,0*(t:ℝ)):Plane) = (x,0)
    simp
  obtain ⟨S,sa,agree⟩ := superpose a
  rw [← e] at sa agree
  obtain ⟨J,hj⟩ := integration ℝ
  let one : I := ⟨1,by simp [I]⟩
  let V := (ContinuousMap.evalCLM ℝ one).comp J
  have an : AnalyticAt ℝ (fun q : Plane => q.2*V (S (U q))) (x,0) :=
    analyticAt_snd.mul ((V.analyticAt _).comp (sa.comp (U.analyticAt _)))
  apply an.congr
  filter_upwards [U.continuous.continuousAt.eventually agree] with q hq
  let f := S (U q)
  obtain ⟨j0,g,eg,dg⟩ := hj f
  have ef (t : I) : f t = ρ (q.1,q.2*t) := hq t
  have c : ContinuousOn (fun t : ℝ => ρ (q.1,q.2*t)) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one,continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr (fun t => ef t)
  have l : V f = ∫ t in (0:ℝ)..1, ρ (q.1,q.2*t) := by
    have deriv : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt g (ρ (q.1,q.2*t)) t := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      simpa only [ef] using dg ⟨t,ht⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv c.intervalIntegrable,
      show g 0 = 0 from (eg ⟨0,by simp [I]⟩).trans j0,sub_zero]
    exact (eg one).symm
  change q.2*V f = _
  rw [l,intervalIntegral.mul_integral_comp_mul_left (f := fun s => ρ (q.1,s)),mul_zero,mul_one]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist
