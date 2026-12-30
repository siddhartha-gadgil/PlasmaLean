/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressSquare

/-! # Time-tested physical work as a Cartesian Green formula -/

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

/-- The Green pairing of a tensor T with proposed row divergence g. -/
def flux (D : Set Space) (T : Fin 3 → Space → Space) (g Y : Space → Space) :=
  ∫ x in D, pairing T Y x + ⟪g x,Y x⟫

/-- L² rows and row divergence in the vector distributional convention. -/
def RowDiv (D : Set Space) (T : Fin 3 → Space → Space) (g : Space → Space) : Prop :=
  (∀ i, MemLp (T i) 2 (volume.restrict D)) ∧ MemLp g 2 (volume.restrict D) ∧
    ∀ Y : Space → Space, ContDiff ℝ 1 Y → IntegrableOn (pairing T Y) D ∧
      (tsupport Y ⊆ interior D → flux D T g Y = 0)

theorem inner_int {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : Space → E} (m : MemLp f 2 (volume.restrict D)) (n : MemLp g 2 (volume.restrict D)) :
    IntegrableOn (fun y => ⟪f y,g y⟫) D := by
  apply (m.norm.integrable_mul n.norm).mono' (m.aestronglyMeasurable.inner n.aestronglyMeasurable)
  exact Eventually.of_forall (fun y => norm_inner_le_norm _ _)

/-- The apparent derivative of Q has disappeared from this pairing. -/
theorem green_formula (s : WallPath.Side D B) (c : ContDiff ℝ 1 Y)
    (m : MemLp Q 2 (volume.restrict D)) (n : MemLp d 2 (volume.restrict D))
    (r : MemLp v 2 (volume.restrict D)) :
    IntegrableOn (pairing (row B Q d μ τ) Y) D ∧
    flux D (row B Q d μ τ) (source B Q v μ ρ) Y =
      μ⁻¹ * (∫ y in D, ⟪Q y,frozen Y B y⟫) + τ*(∫ y in D, ⟪d y,fieldDiv Y y⟫) -
      ρ*(∫ y in D, ⟪v y,Y y⟫) := by
  have eq : ∀ᵐ z ∂volume.restrict D, pairing (row B Q d μ τ) Y z + ⟪source B Q v μ ρ z,Y z⟫ =
      μ⁻¹ * ⟪Q z,frozen Y B z⟫ + τ*⟪d z,fieldDiv Y z⟫ - ρ*⟪v z,Y z⟫ := by
    filter_upwards [ae_restrict_mem s.md] with z h
    exact local_green s c h
  have y := mem s.cp c.continuous
  have qa := (inner_int m (WallPath.Nonlinear.frozen_mem s c)).const_mul μ⁻¹
  have da := (inner_int n (mem s.cp (continuous_fieldDiv c))).const_mul τ
  have wa := (inner_int r y).const_mul ρ
  constructor
  · refine (((qa.add da).sub wa).sub
      (inner_int (source_mem (μ := μ) (ρ := ρ) s m r) y)).congr ?_
    filter_upwards [eq] with z h
    exact (eq_sub_of_add_eq h).symm
  unfold flux
  rw [integral_congr_ae eq]
  erw [integral_sub (qa.add da) wa,integral_add qa da,
    integral_const_mul,integral_const_mul,integral_const_mul]

/-- The bulk equation says exactly that the Green pairing vanishes on
interior tests, so the candidate is the actual L² row divergence. -/
theorem rows (s : WallPath.Side D B)
    (m : MemLp Q 2 (volume.restrict D)) (n : MemLp d 2 (volume.restrict D))
    (r : MemLp v 2 (volume.restrict D))
    (weak : ∀ Y, ContDiff ℝ 1 Y → tsupport Y ⊆ interior D →
      flux D (row B Q d μ τ) (source B Q v μ ρ) Y = 0) :
    RowDiv D (row B Q d μ τ) (source B Q v μ ρ) :=
  ⟨row_mem s m n,source_mem s m r,fun Y c =>
    ⟨(green_formula (μ := μ) (τ := τ) (ρ := ρ) s c m n r).1,weak Y c⟩⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
