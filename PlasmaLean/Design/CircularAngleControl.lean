/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularAngleSeparation
public import PlasmaLean.Design.CircularAngleTotal

/-! # Field direction separation on the original analytic torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Metric
open scoped RealInnerProductSpace

open CoilControl

theorem IrrationalTorus.angle_control {P : Poly} {R z : ℝ → ℝ → ℝ} {ω c D : ℝ}
    (i : IrrationalTorus P R z ω) (vac : VacuumField domain (target P))
    (sub : range (torusMap R z) ⊆ domain)
    (seed : ImmersedSeed (torusMap R z) (target P ∘ torusMap R z) ω)
    (irr : Irrational ω) (pc : 0 < c) (pd : 0 < D) :
    let K := torusMap R z
    let B := target P
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ {x r b : ℝ}
      (a : WindingTrace K (B ∘ K) (u^3) x r b) (V : Space → Space) {δ : ℝ},
      0 < δ → VacuumField (thickening δ (range K)) V → (∀ y, V (K y) = a.X y) →
      (∀ p ∈ thickening δ (range K), ‖V p-B p‖ ≤ u^2*D ∧
        ‖fderiv ℝ V p-fderiv ℝ B p‖ ≤ u^2*D) →
      c*u^2 < |b| → ∀ y (l : ℝ), g*u^2 ≤ ‖V (K y)-l • B (K y)‖ := by
  intro K B
  obtain ⟨w,_,_,cw,wx,wu,vel⟩ := i.smooth_clock
  obtain ⟨M,pm,bd⟩ := periodic_scalar_bound cw.continuous wx wu
  obtain ⟨N,pn,frame⟩ := transverse_frame seed
    (fun a v => congrArg B (seed.kx a v)) (fun a v => congrArg B (seed.ku a v))
  have db (y) : DifferentiableAt ℝ B (K y) :=
    (vac.analyticOnNhd _ (sub (mem_range_self y))).differentiableAt
  have avg := angle_pointwise seed irr db (by positivity : 0 < c/4) pd pm
    (fun y => ⟨w y,bd y,(vel y).2⟩)
  have tiny : ∀ᶠ u : ℝ in 𝓝[>] 0, N*(u+u^2*D^2/2) < c/4 :=
    (show Continuous (fun u : ℝ => N*(u+u^2*D^2/2)) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simp [pc] : N*(0+0^2*D^2/2) < c/4))
  refine ⟨(c/2)/N,by positivity,?_⟩
  filter_upwards [avg,tiny,self_mem_nhdsWithin] with u est sm pu
  intro x r b a V δ pδ v val near large y
  have mem (m) : K m ∈ thickening δ (range K) := self_subset_thickening pδ _ (mem_range_self m)
  have av := est a V (fun m => (v.analyticOnNhd _ (mem m)).differentiableAt) val
    (fun m => near _ (mem m)) y
  obtain ⟨d,hd,Q,cap,orth,eq⟩ := frame y
  exact transverse_test (show 0 < u from pu) pn hd cap orth eq sm (near _ (mem y)).1
    (by rw [val]; exact a.jump y) large av

end PlasmaLean.Circular.Construction.Flow
