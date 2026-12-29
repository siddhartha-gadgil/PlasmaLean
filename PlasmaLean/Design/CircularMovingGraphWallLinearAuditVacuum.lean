/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditPair

/-! # Vacuum testing and mass in physical variables -/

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

variable (e : Strain u s)

/-- The minimizing vacuum strain remains orthogonal to all invisible perturbations
also for a finite-energy displacement. -/
theorem orthogonal (x : s.V) {z : ShellL2 (Exterior v W)}
    (hz : WallVacuum.Invisible (Exterior v W) z) : ⟪e.B₃ x,z⟫ = 0 := by
  induction x using s.dense.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_const
  | ih a =>
    rw [e.eq₃]
    exact (ambient u a).2 z hz

theorem vacuum_pair (x : s.V) (a : Motion i o Ψ) {Z : Space → Space}
    (d : WallMotion i o Ψ W (first a) (last a) (X a) (Y a) Z) :
    ⟪e.B₃ x,responseMap u a⟫ =
      ∫ y in Exterior v W, ⟪e.B₃ x y,frozen Z (H+v.correction.Y) y⟫ := by
  obtain ⟨Ω,vac,sub,ej⟩ := u.pressure.2.2.1
  have m := wall_launch_mem v u.wall.cp u.wall.inside vac sub d.cz
  rw [tested m,← sub_eq_zero,← inner_sub_right]
  apply orthogonal
  intro A c
  have h := (c.mem (compact u)).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  rw [tested h,inner_sub_left]
  have p := vacuum_work v u.ref u.axis u.reg u.last u.outer u.wall.op u.wall.cp
    u.wall.inside u.gap vac sub ej d c
  apply sub_eq_zero.mpr
  refine ((ambient u a).1 _ c h).trans (p.symm.trans ?_)
  rw [← tested h]
  exact integral_congr_ae (m.coeFn_toLp.mono fun _ hy => by dsimp; rw [hy])

private theorem pair_scale {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (p : 0 < r) (m d : E) :
    ⟪m,√r • d⟫ = r*⟪(√r)⁻¹ • m,d⟫ := by
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    show r * (√r)⁻¹ = √r by
      conv_lhs => lhs; rw [← Real.sq_sqrt p.le]
      rw [sq,mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr p).ne',mul_one] ]

theorem pair_mass (hr : 0 < ρ) (hs : 0 < σ)
    (w : Dilation.KineticSpace v) (a : Motion i o Ψ) :
    ⟪w,mass i o Ψ v ρ σ a⟫ =
      ρ*⟪coreField v ρ w,plasmaX i o Ψ v a⟫ + σ*⟪shellField v σ w,plasmaY i o Ψ v a⟫ := by
  rw [WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (pair_scale hr w.ofLp.1 (plasmaX i o Ψ v a))
    (pair_scale hs w.ofLp.2 (plasmaY i o Ψ v a))

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
