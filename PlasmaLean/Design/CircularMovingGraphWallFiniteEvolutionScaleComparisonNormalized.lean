/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonExceptional

/-! # Normalized mean square cost of a moving layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

open Bath.Burn Bath.Burn.Rel Rel.Mild
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Flight Flight.Species
open Pulse Cuts PhaseData
open Spatial Stress MeteredRun
open scoped NNReal

variable {τ b c perm ξ η k L T Λ t : ℝ} {w : Device τ b} {D : Set Space}
    {P : ℝ → Space ≃ₜ Space} {C δ ρ σ ε : ℝ}

namespace Bulk

variable {E : Type} [NormedAddCommGroup E] {bad : Set Space}
    {f : Space → E} {a b₀ M V : ℝ}

theorem order (p : 1 ≤ L) (v : 0 ≤ V) :
    (a^2 * (M*L^2) + (b₀/L)^2 * (L^3*V)) / L^3 ≤ (a^2*M + b₀^2*V)/L := by
  have o : 0 < L := zero_lt_one.trans_le p
  have g : b₀^2*V ≤ b₀^2*V*L := le_mul_of_one_le_right (by positivity) p
  apply le_trans _ (div_le_div_of_nonneg_right (add_le_add (le_refl (a^2*M))
    (show b₀^2 * V/L ≤ b₀^2*V from (div_le_iff₀ o).mpr g)) o.le)
  apply le_of_eq
  field_simp

theorem split_normalized (p : 1 ≤ L) (m : MeasurableSet D) (c : IsCompact (closure D))
    (mb : MeasurableSet bad) (fb : volume bad ≠ ⊤) (sz : volume.real bad ≤ M*L^2)
    (mf : AEStronglyMeasurable f (volume.restrict (Dilation.back L ⁻¹' D)))
    (bd : ∀ᵐ z ∂volume.restrict (Dilation.back L ⁻¹' D), ‖f z‖ ≤ a)
    (off : ∀ᵐ z ∂volume.restrict (Dilation.back L ⁻¹' D), z ∉ bad → ‖f z‖ ≤ b₀/L) :
    SquareBound (Dilation.back L ⁻¹' D) L (a^2*M + b₀^2*volume.real D) f := by
  have o := zero_lt_one.trans_le p
  have u := c.image (show Continuous (fun x : Space => L • x) by fun_prop)
  have b : Dilation.back L ⁻¹' D ⊆ (fun x : Space => L • x) '' closure D :=
    fun y e => ⟨_,subset_closure e,smul_inv_smul₀ o.ne' y⟩
  have d : volume (Dilation.back L ⁻¹' D) < ⊤ := (measure_mono b).trans_lt u.measure_lt_top
  obtain ⟨i,j⟩ := split_square mb fb d.ne mf bd off
  rw [volume_scale o m] at j
  exact ⟨i,(div_le_div_of_nonneg_right (j.trans
    (add_le_add (mul_le_mul_of_nonneg_left sz (sq_nonneg _)) (le_refl _))) (by positivity)).trans
      (order p measureReal_nonneg)⟩

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
