/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhysicalForm
public import PlasmaLean.Theory.Circular.ArcTime

/-! # Reparametrizing one bounce by the physical clock -/

public section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

theorem state_periodic (x : ℝ × Plane) : D.state (2*π,x) = D.state (0,x) := by
  simp [state,spatial,angle,velocity,phaseAngle,phaseVelocity]

theorem timed_arc {ε b δ : ℝ} {z : ℝ → Plane} {P : (Euclid3 × ℝ) → (Euclid3 × ℝ) → Prop}
    (hd : 0 < δ) (cw : ContinuousOn (fun u => D.clock ε (u,b,z u)) (Icc 0 (2*π)))
    (step : ∀ u ∈ Icc 0 (2*π), let x := (u,b,z u)
      δ ≤ D.clock ε x ∧ HasDerivAt z (D.drift ε x) u ∧ DifferentiableAt ℝ D.state x ∧
        P (D.state x) ((D.clock ε x)⁻¹ • fderiv ℝ D.state x (D.direction ε x))) :
    ∃ T ≥ 2*π*δ, ∃ γ : ℝ → Euclid3 × ℝ, γ 0 = D.state (0,b,z 0) ∧
      γ T = D.state (0,b,z (2*π)) ∧ ∀ t ∈ Icc 0 T, ∃ v, HasDerivAt γ v t ∧ P (γ t) v := by
  obtain ⟨lower,U,u0,uT,du⟩ := arc_time hd cw (fun u hu => (step u hu).1)
  let X := fun u => (u,b,z u)
  refine ⟨_,lower, D.state ∘ X ∘ U,?_,?_,?_⟩
  · simp only [Function.comp_apply,u0,X]
  · simp only [Function.comp_apply,uT,X,D.state_periodic]
  intro t ht
  obtain ⟨mem,d⟩ := du t ht
  obtain ⟨_,dz,ds,hp⟩ := step (U t) mem
  have dx : HasDerivAt X (D.direction ε (X (U t))) (U t) :=
    (hasDerivAt_id' _).prodMk ((hasDerivAt_const _ b).prodMk dz)
  exact ⟨_,(ds.hasFDerivAt.comp_hasDerivAt (f := X) (U t) dx).scomp t d,hp⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
