/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterRow

/-! # Coercivity of the surface cost in all directions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Affine

variable {S z : ℝ → ℝ → ℝ} {Ψ : Space ≃ₜ Space} {o : CurvedFace}
variable {d e : ℝ × Space} {c : Space}


theorem homogeneous (Ψ : Space ≃ₜ Space) (o : CurvedFace) (d : ℝ × Space) (s : ℝ) :
    cost Ψ o (s • d) = s^2 * cost Ψ o d := by
  have e (x : Plane) : component Ψ o (s • d) x = s*component Ψ o d x := by
    simp only [component,change,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,
      ← smul_add,real_inner_smul_left]
  unfold cost weightedRow
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [e]
  ring

theorem coercive (h : EmbeddedTorus S z) (a : RegularMove Ψ) (b : movedPoint Ψ o = Forms.torusMap S z) :
    ∃ m > (0:ℝ), ∀ d : ℝ × Space, m * ‖d‖^2 ≤ cost Ψ o d := by
  have g : Continuous (movedPoint Ψ o) := b.symm ▸ h.contDiff_torusMap.continuous
  have u : Continuous o.area := jac_cont o.toClockFace
  let K := sphere (0 : ℝ × Space) 1
  have k : IsCompact K := isCompact_sphere _ _
  have e (d : ℝ × Space) (hd : d ∈ K) : ‖d‖ = 1 := by
    simpa only [K,mem_sphere,dist_zero_right] using hd
  have r : ContinuousOn (cost Ψ o) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f := fun d : K => fun x => o.area x * component Ψ o d x * component Ψ o d x
    let j := fun x => o.area x * (‖movedPoint Ψ o x‖ + 1)^2
    change Continuous fun d : K => ∫ x, f d x ∂cellMeasure
    refine continuous_of_dominated (bound:=j) ?_ ?_
      (cell_integrable (u.mul ((g.norm.add continuous_const).pow 2))) ?_
    · intro d
      have c := component_continuous h a b d
      exact ((u.mul c).mul c).aestronglyMeasurable
    · intro d
      filter_upwards with x
      have p := e _ d.property
      have q := (norm_fst_le d.val).trans p.le
      have l := (norm_snd_le d.val).trans p.le
      have i : |component Ψ o d x| ≤ ‖movedPoint Ψ o x‖ + 1 := by
        apply (abs_real_inner_le_norm _ _).trans
        rw [a.normal_unit o,mul_one,change]
        apply (norm_add_le _ _).trans
        rw [norm_smul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) q) l
      have y : 0 < o.area x := jac_positive o.toClockFace x
      unfold f j
      rw [Real.norm_eq_abs,mul_assoc,← sq,abs_mul,abs_of_pos y,abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) i 2) y.le
    filter_upwards with x
    have w : Continuous fun d : K => component Ψ o d x :=
      ((continuous_subtypeVal.fst.smul continuous_const).add continuous_subtypeVal.snd).inner
        continuous_const
    exact (continuous_const.mul w).mul w
  obtain ⟨m,p,l⟩ := k.exists_forall_le' r (fun d hd =>
    definite h a b (norm_ne_zero_iff.mp ((e d hd).symm ▸ one_ne_zero)))
  refine ⟨m,p,?_⟩
  intro d
  by_cases b : d = 0
  · rw [b,norm_zero,zero_pow (by simp),mul_zero]
    exact weightedRow_nonneg _ _
  have n := norm_ne_zero_iff.mpr b
  have t : ‖d‖⁻¹ • d ∈ K := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ n]
  have j := mul_le_mul_of_nonneg_right (l _ t) (sq_nonneg ‖d‖)
  rw [homogeneous] at j
  exact j.trans_eq (by field_simp)

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
