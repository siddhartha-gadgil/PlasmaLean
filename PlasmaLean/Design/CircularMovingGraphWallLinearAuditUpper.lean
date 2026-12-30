/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCost

/-! # An upper form bound without a trace or vacuum convergence assumption -/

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

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

theorem magnetic_estimate (a : Motion i o Ψ) {Z : Space → Space}
    (d : WallMotion i o Ψ W (first a) (last a) (X a) (Y a) Z) :
    let M := wallMagnetic v W (X a) (Y a) (responseMap u a)
    i.loadHalf (first a) + o.loadHalf (last a) ≤ C*M ∧
    M ≤ wallMagnetic v W (X a) (Y a) (frozen Z (H+v.correction.Y)) := by
  obtain ⟨Ω,vac,sub,ej⟩ := u.pressure.2.2.1
  have h : WallResponse v H W (last a) (responseMap u a) := least u a
  obtain ⟨T,g,_⟩ := wall_minimum v u.ref u.axis u.reg u.first u.last u.inner u.outer u.wall.op
    u.wall.cp u.wall.inside u.gap vac sub ej u.lower d
  refine ⟨?_,?_⟩
  · rw [(u.stable _ _ _ _ (valid a)).1.unique h (show WallResponse v H W (last a) T from g.1)]
    exact g.2.2
  exact add_le_add_right (h.2 _ ⟨wall_launch_mem v u.wall.cp u.wall.inside vac sub d.cz,
    fun _ ca => vacuum_work v u.ref u.axis u.reg u.last u.outer u.wall.op
      u.wall.cp u.wall.inside u.gap vac sub ej d ca⟩) _

private theorem combined {M N P Q f g C A B : ℝ}
    (m : M ≤ N) (t : f+g ≤ C*M) (a : P ≤ A*f) (b : Q ≤ B*g)
    (pc : 0 ≤ C) (pa : 0 ≤ A) (pb : 0 ≤ B) (pf : 0 ≤ f) (pg : 0 ≤ g) :
    M + P + Q ≤ (1+(A+B)*C)*N := by
  have h : (A+B)*(f+g) ≤ (A+B)*(C*M) := mul_le_mul_of_nonneg_left t (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left m (show 0 ≤ 1+(A+B)*C by positivity))
  linarith only [a,b,h,mul_nonneg pa pg,mul_nonneg pb pf]

/-- Uniform bound by the unprojected volume graph norm for any three tests
having the prescribed normal traces. -/
theorem graph_upper (pm : 0 < μ) (hr : 0 < ρ) (hs : 0 < σ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (a : Motion i o Ψ) {Z : Space → Space},
      WallMotion i o Ψ W (first a) (last a) (X a) (Y a) Z →
      ‖s.i a‖^2 ≤ L*wallMagnetic v W (X a) (Y a) (frozen Z (H+v.correction.Y)) +
        wallCompression v (X a) (Y a) γ p q +
        (ρ*Load.energy (Core v) (X a)+σ*Load.energy (Middle v) (Y a)) := by
  obtain ⟨A,pA,x⟩ := potential_bound i (jump_reg u).1
  obtain ⟨B,pB,y⟩ := potential_bound o (jump_reg u).2
  have pc := u.pos
  refine ⟨μ⁻¹*(1+(A+B)*C),by positivity,?_⟩
  intro a Z d
  obtain ⟨v₁,v₂,v₃,v₄⟩ := d.labels u.reg
  obtain ⟨t,m⟩ := magnetic_estimate u a d
  rw [s.norm_sq,one_mul,action_eq,wallQuadratic,kinetic_norm hr hs,mul_assoc μ⁻¹]
  apply add_le_add_left
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact combined m t ((le_abs_self _).trans (x _ v₁ v₂)) ((le_abs_self _).trans (y _ v₃ v₄))
    pc.le pA pB (i.loadHalf_nonneg _) (o.loadHalf_nonneg _)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
