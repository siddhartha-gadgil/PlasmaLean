/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressRows

/-! # Square integrability of the pressure, tensor and represented bulk terms -/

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

namespace Stress
open Audit


variable {D : Set Space} {B Q Y v : Space → Space} {d : Space → ℝ}
    {μ τ ρ : ℝ} {x : Space}

/-- Bounded coefficients on the compact closure preserve the L² volume class. -/
theorem bilinear_mem {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {A : Space → E} (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : ContinuousOn A (closure D)) (m : MemLp Q 2 (volume.restrict D))
    (G : E × Space → F) (g : Continuous G)
    (b : ∀ a q, ‖G (a,q)‖ ≤ ‖a‖ * ‖q‖) :
    MemLp (fun x => G (A x,Q x)) 2 (volume.restrict D) := by
  obtain ⟨M,h⟩ := cp.exists_bound_of_continuousOn c
  have e := (c.mono subset_closure).aestronglyMeasurable (μ := volume) md
  apply (m.const_smul M).mono (g.comp_aestronglyMeasurable (e.prodMk m.aestronglyMeasurable))
  filter_upwards [ae_restrict_mem md] with x hx
  rw [Pi.smul_apply,norm_smul]
  exact (b _ _).trans (mul_le_mul_of_nonneg_right
    ((h x (subset_closure hx)).trans (Real.le_norm_self _)) (norm_nonneg _))

/-- The magnetic pressure term is square integrable. -/
theorem pressure_mem (s : WallPath.Side D B) (m : MemLp Q 2 (volume.restrict D))
    (n : MemLp d 2 (volume.restrict D)) :
    MemLp (pressure B Q d μ τ) 2 (volume.restrict D) :=
  (n.const_mul (-τ)).add ((bilinear_mem s.cp s.md s.cont m (fun p => ⟪p.1,p.2⟫)
    (continuous_fst.inner continuous_snd) (fun _ _ => norm_inner_le_norm _ _)).const_mul μ⁻¹)

/-- The body term uses only the bounded Jacobian of the equilibrium field. -/
theorem body_mem (s : WallPath.Side D B) (m : MemLp Q 2 (volume.restrict D)) :
    MemLp (body B Q μ) 2 (volume.restrict D) := by
  obtain ⟨Ω,o,h,c⟩ := s.ext
  have k := (c.continuousOn_fderiv_of_isOpen o le_rfl).mono h
  exact (bilinear_mem s.cp s.md k m (fun p => p.1 p.2)
    (continuous_fst.clm_apply continuous_snd) (fun a q => a.le_opNorm q)).const_smul μ⁻¹

/-- Bulk acceleration and magnetic body force together prescribe an L² field. -/
theorem source_mem (s : WallPath.Side D B) (m : MemLp Q 2 (volume.restrict D))
    (n : MemLp v 2 (volume.restrict D)) :
    MemLp (source B Q v μ ρ) 2 (volume.restrict D) :=
  (body_mem (μ := μ) s m).neg.sub (n.const_smul ρ)

/-- Every Cartesian row of the actual linearized tensor is in L². -/
theorem row_mem (s : WallPath.Side D B) (m : MemLp Q 2 (volume.restrict D))
    (n : MemLp d 2 (volume.restrict D)) (i : Fin 3) :
    MemLp (row B Q d μ τ i) 2 (volume.restrict D) := by
  have a := bilinear_mem s.cp s.md s.cont m (fun p => p.2 i • p.1)
    (by fun_prop) (by
      intro x y
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (norm_nonneg _))
  have z : MemLp (fun _ => coordVec i) ⊤ (volume.restrict D) :=
    memLp_top_of_bound aestronglyMeasurable_const ‖coordVec i‖ (Eventually.of_forall (fun _ => le_rfl))
  have b : MemLp (fun x => pressure B Q d μ τ x • coordVec i) 2 (volume.restrict D) :=
    (pressure_mem s m n).smul z
  unfold row
  simp_rw [mul_smul]
  exact (a.const_smul μ⁻¹).sub b

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
