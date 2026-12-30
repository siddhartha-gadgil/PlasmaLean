/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltImpulseFamily
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltConeBill

/-! # Angular derivative of the tangential correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

variable {m : Fin 6 → ℝ} {b : Kernel} {a : Symbol} {K : Space → ℝ}

def spinCost : ℝ := 1 + ∑ i, ‖spin i‖^2

theorem spinCost_pos : 0 ≤ spinCost := by unfold spinCost; positivity

theorem kappa_scale {v : Space → Space} {g : Space → ℝ} (w : Ray)
    (dv : DifferentiableAt ℝ v (w:Space)) (dg : DifferentiableAt ℝ g (w:Space))
    {M B : ℝ} (u : ‖v w‖ ≤ M) (j : |kappa v w| ≤ M)
    (a : |g w| ≤ B) (d : ‖fderiv ℝ g (w:Space)‖ ≤ B) :
    |kappa (g • v) w| ≤ spinCost * M * B := by
  have pm := (norm_nonneg _).trans u
  have pb := (norm_nonneg _).trans d
  let F := fun i => ⟪fderiv ℝ g (w:Space) (spin i w) • v w,spin i w⟫
  have cost (i) : |F i| ≤ ‖spin i‖^2 * M * B := by
    have bound : ‖spin i w‖ ≤ ‖spin i‖ := by
      simpa only [mem_sphere_zero_iff_norm.mp w.property,mul_one] using (spin i).le_opNorm w
    have e := (fderiv ℝ g (w:Space)).le_opNorm (spin i w)
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [norm_smul]
    exact (mul_le_mul (mul_le_mul (e.trans (mul_le_mul d bound (norm_nonneg _) pb)) u
      (norm_nonneg _) (by positivity)) bound (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have eq : kappa (g • v) w = g w * kappa v w - ∑ i, F i := by
    unfold kappa
    have m (p : Space) : fderiv ℝ (g • v) (w:Space) p =
        g w • fderiv ℝ v (w:Space) p + fderiv ℝ g (w:Space) p • v w := by
      rw [fderiv_smul dg dv]
      rfl
    simp only [m,inner_add_left,real_inner_smul_left,Finset.sum_add_distrib,
      ← Finset.mul_sum,F]
    ring
  rw [eq,spinCost]
  have c := (Finset.abs_sum_le_sum_abs F Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => cost i))
  rw [← Finset.sum_mul,← Finset.sum_mul] at c
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (mul_le_mul a j (abs_nonneg _) pb) c).trans_eq (by ring)

theorem tangent_cost_exists (pm : ∀ i, 0 < m i) (R : ℝ) :
    ∃ T ≥ (1:ℝ), ∀ {b : Kernel}, Regular b → ∀ ξ i (w : Ray) p, ‖p‖ ≤ R →
      ∀ B : ℝ, |b ξ i w p| ≤ B → ‖fderiv ℝ (fun y => b ξ i y p) (w:Space)‖ ≤ B →
        |kappa (tangent m (directed m b ξ) i p) w| ≤ T * B := by
  obtain ⟨Z,pz,f⟩ := tangent_bounds pm (axis_smooth pm) R
  refine ⟨max 1 (spinCost*Z),le_max_left _ _,?_⟩
  intro b s ξ i w p hp B ub ud
  have v : ContDiff ℝ 2 (tangent m (axis m) i p) :=
    (tangent_smooth pm (axis_smooth pm) i).comp (f:=fun y : Space => (p,y))
      (contDiff_const.prodMk contDiff_id)
  have g : ContDiff ℝ 2 (fun y => b ξ i y p) :=
    (s.slice ξ i).comp (f:=fun y : Space => (y,p)) (contDiff_id.prodMk contDiff_const)
  rw [show tangent m (directed m b ξ) i p =
    (fun y => b ξ i y p) • tangent m (axis m) i p from funext (directed_tangent m b ξ i p)]
  exact (kappa_scale (v:=tangent m (axis m) i p) (g:=fun y => b ξ i y p)
    w (v.differentiable (by norm_num) _) (g.differentiable (by norm_num) _)
    (f i p hp w).1 (f i p hp w).2 ub ud).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ((abs_nonneg _).trans ub))


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
