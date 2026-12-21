/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularGermGeometry

/-! # Exact analytic field on the angular cover with prescribed pressure jump -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

open scoped RealInnerProductSpace
open PlasmaLean.Circular.Construction.Flow

structure AnalyticTrace (K B : Map3) (t x r : ℝ) where
  F : Label
  A : Label
  X : Map3
  c : ℝ
  af : AnalyticOnNhd ℝ F univ
  aa : AnalyticOnNhd ℝ A univ
  ax : AnalyticOnNhd ℝ X univ
  fx : ∀ a u, F (a+2*π,u) = F (a,u)
  fu : ∀ a u, F (a,u+2*π) = F (a,u)+2*π*c
  px : ∀ a u, A (a+2*π,u) = A (a,u)+2*π
  pu : ∀ a u, A (a,u+2*π) = A (a,u)
  jac : ∀ z, fderiv ℝ A z (1,0) ∈ Icc (1/2) 2
  xa : ∀ a u, X (a+2*π,u) = X (a,u)
  xu : ∀ a u, X (a,u+2*π) = X (a,u)
  dual : ∀ z v, ⟪X z,fderiv ℝ K z v⟫ = fderiv ℝ F z v
  jump : ∀ z, ‖X z‖^2 = ‖B z‖^2 + 2*t
  flow : ∀ z, ∃ v w : ℝ, r ≤ w ∧ fderiv ℝ K z (v,w) = X z ∧ fderiv ℝ A z (v,w) = x*w

namespace ImmersedSeed
variable {K B : Map3} {ω : ℝ} (h : ImmersedSeed K B ω)

include h in
theorem realize {t x r : ℝ} {G : TiltGraph ((induced K B).H t) ((induced K B).V t) (1/2) 2 x 0}
    (tr : (induced K B).Trace t x r G) (af : AnalyticOnNhd ℝ G.F univ)
    (aa : AnalyticOnNhd ℝ G.A univ) : Nonempty (AnalyticTrace K B t x r) := by
  have a (u v) : G.F (u+2*π,v) = G.F (u,v) := by simpa using G.fa u v
  obtain ⟨px,pu⟩ := surfaceGrad_periodic h.kx h.ku a G.fu
  refine ⟨⟨G.F,G.A,surfaceGrad K G.F,G.c,af,aa,gradient_analytic h.ak af h.imm,
    a,G.fu,G.pa,G.pu,G.bound,px,pu,fun z => (surfaceGrad_spec (h.imm z)).2,?_,?_⟩⟩
  · intro z
    rw [← induced_energy (B := B) G.F (h.imm z)]
    have e := (tr z).1
    simpa [MetricData.level,induced,real_inner_self_eq_norm_sq,TiltGraph.mom] using e
  · intro z
    exact ⟨_,_,(tr z).2.1,induced_gradient K B G.F z,(tr z).2.2⟩

end ImmersedSeed

end PlasmaLean.Circular.CoilControl.Newton
