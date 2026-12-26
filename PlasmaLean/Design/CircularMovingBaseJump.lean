/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingWeakPressure

/-! # Pointwise pressure balance on reparametrized faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData Stress RotationSeries
open scoped Classical

def CurvedFace.BaseJump (i : CurvedFace) (L μ p q : ℝ) : Prop :=
  ∀ z, ‖(L • i.Y) (i.toTestFace.map z)‖^2 - ‖(L • i.X) (i.toTestFace.map z)‖^2 =
    2*μ*(p-q)

theorem CurvedFace.baseJump_of_trace (i : CurvedFace) {K : Map3} {X Y : Space → Space}
    {L μ p q t x r b : ℝ}
    (hx : i.X = X) (hy : i.Y = Y) (ran : range i.toTestFace.map = range K)
    (trace : WindingTrace K (X ∘ K) t x r b) (val : ∀ y, Y (K y) = trace.X y)
    (scale : L^2*t = μ*(p-q)) : i.BaseJump L μ p q := by
  intro z
  obtain ⟨y,ey⟩ := ran.subset (mem_range_self z)
  rw [← ey,hx,hy,Pi.smul_apply,Pi.smul_apply,val,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,sq_abs,trace.jump,Function.comp_apply]
  linarith

theorem CoerciveShellStack.observation_jump {R z S w : ℝ → ℝ → ℝ} {F G : Space → Space}
    {L μ p q x τ : ℝ} {j : CurvedFace}
    (o : CoerciveShellStack j R z S w F G L μ p q 0 x 0 τ)
    (pos : ∀ a u, 0 < S a u)
    (small : ∀ y ∈ closure (core S w), infDist y mirrorAxis < 1) :
    let K := torusMap S w
    ∃ (δ : ℝ) (W : Space → Space), 0 < δ ∧
      let U := thickening δ (range K)
      VacuumField U (L • W) ∧
      (∀ φ, meridional K (L • W) φ = L*(2*π*0)) ∧
      (∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-0) ∧
        ∃ tr : WindingTrace K (G ∘ K) t x r 0, ∀ y, W (K y) = tr.X y) ∧
      Equilibrium (core S w ∪ U) μ
        ((core R z).piecewise (fun _ => p) ((core S w).piecewise (fun _ => q) (fun _ => 0)))
        ((core R z).piecewise F ((core S w).piecewise (L • G) (L • W))) ∧
      ∃ t r : ℝ, 0 < r ∧ L^2*t = μ*(q-0) ∧
      ∃ i : CurvedFace, i.X = G ∧ i.Y = W ∧ i.ω = x ∧ i.lower = r ∧
        range i.toTestFace.map = range K ∧
        i.BaseJump L μ q 0 ∧ core i.R i.z = core S w ∧ i.Outward (core i.R i.z) ∧
        (∀ a u, 0 < i.R a u) ∧
        (∀ y ∈ closure (core i.R i.z), infDist y mirrorAxis < 1) ∧
        VacuumField U (L • i.Y) ∧ poloidalPeriod (L • i.Y) i.R i.z 0 = 0 ∧
        IsOpen U ∧ range i.toTestFace.map ⊆ U ∧ CoerciveShells j p q μ L i U τ := by
  obtain ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,ei,oi,pi,thin,vi,zero,op,sub,h⟩ :=
    o.observation_period pos small
  refine ⟨δ,W,pd,vac,per,tr,eq,t,r,pr,jump,i,hx,hy,hw,hl,ran,?_,ei,oi,pi,thin,vi,zero,op,sub,h⟩
  obtain ⟨_,_,_,scale,trace,val⟩ := tr
  exact i.baseJump_of_trace hx hy ran trace val scale

end Persist
end PlasmaLean.Circular.Construction.Flow
