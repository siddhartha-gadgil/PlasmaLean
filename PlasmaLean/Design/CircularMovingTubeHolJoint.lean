/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTubeHolDeriv

/-! # Analytic identities for the moving Hamiltonian pencil -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData Setup
open scoped Interval

namespace MetricSheet
variable {t m M β : ℝ} {S T : MetricSheet t m M β} {z w : Angles}
    {q : Plan} {x y D A B J Q : ℝ}



abbrev TubePoint := ℂ × Angles × State5

def RegularAt (S T : MetricSheet t m M β) (z : Angles) (v : State5) :=
  v.2.2.1 ≠ 0 ∧ S.HolAt z (position v) ∧ T.HolAt z (position v) ∧ S.HolAt z (v.1,0)

private theorem dpencil {p : TubePoint} {a b c : TubePoint → ℂ}
    (u : ℝ) (da : DifferentiableAt ℂ a p) (db : DifferentiableAt ℂ b p)
    (dc : DifferentiableAt ℂ c p) :
    DifferentiableAt ℂ (fun q => pencil u (a q) (b q) (c q) q.1) p := by
  unfold pencil
  fun_prop

theorem Comparison.joint (d : S.Comparison T q x y D A B J Q)
    {u : ℂ} {v : State5} (a : ∀ᶠ p : TubePoint in 𝓝 (u,z,v), RegularAt S T p.2.1 p.2.2) :
    DifferentiableAt ℂ (fun p : TubePoint => d.pair.setup.hval p.1 p.2.1 p.2.2) (u,z,v) ∧
    DifferentiableAt ℂ (fun p : TubePoint => d.pair.setup.vval p.1 p.2.1 p.2.2) (u,z,v) ∧
    DifferentiableAt ℂ (fun p : TubePoint => d.pair.setup.twist p.1 p.2.1 p.2.2) (u,z,v) := by
  obtain ⟨j,s,k,h⟩ := a.self_of_nhds
  have dw : DifferentiableAt ℂ (fun p : TubePoint => position p.2.2) (u,z,v) := by
    unfold position Setup.momentum
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact j)
  have dz : DifferentiableAt ℂ (fun p : TubePoint => p.2.1) (u,z,v) := by fun_prop
  have d₀ : DifferentiableAt ℂ (fun p : TubePoint => (p.2.2.1,(0:ℂ))) (u,z,v) := by fun_prop
  obtain ⟨hs,vs,qs⟩ := HolAt.along s dz dw
  obtain ⟨hk,vk,qk⟩ := HolAt.along k dz dw
  obtain ⟨h₀,v₀,_⟩ := HolAt.along h dz d₀
  have dc := v₀.const_sub ((y-D:ℝ):ℂ)
  let l := (x-y)/D
  refine ⟨dpencil l hs hk ((hs.sub h₀).add (dw.snd.mul dc)),dpencil l vs vk (vs.add dc),?_⟩
  have j₂ : DifferentiableAt ℂ (fun p : TubePoint => p.2.2.2.2.1^2) (u,z,v) := by fun_prop
  have nz : (fun p : TubePoint => p.2.2.2.2.1^2) (u,z,v) ≠ 0 := pow_ne_zero _ j
  have a' := (dpencil l qs qk qs).mul (j₂.inv nz)
  apply a'.congr_of_eventuallyEq
  filter_upwards [a] with p hp
  exact (d.twist_eq _ hp.2.1 hp.2.2.1 hp.2.2.2).trans (div_eq_mul_inv _ _)

theorem Comparison.residual (d : S.Comparison T q x y D A B J Q)
    {u : ℂ} {v : State5} (a : RegularAt S T z v) (ω : ℂ) :
    DifferentiableAt ℂ (JetData.energy (d.pair.setup.H u z)) v ∧
    DifferentiableAt ℂ (winding ω (d.pair.setup.V u z)) v := by
  obtain ⟨j,s,k,h⟩ := a
  have dw : DifferentiableAt ℂ position v := by
    unfold position Setup.momentum
    simp only [div_eq_mul_inv]
    fun_prop (disch := exact j)
  obtain ⟨i,l,_⟩ := d.deriv u s k h
  refine ⟨DifferentiableAt.add ?_ (i.comp v dw),(l.comp v dw).sub ?_⟩
  · simp only [div_eq_mul_inv]
    fun_prop (disch := exact j)
  · fun_prop

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
