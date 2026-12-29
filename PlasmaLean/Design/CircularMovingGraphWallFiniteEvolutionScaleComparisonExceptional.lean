/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonMeasurable

/-! # A quadratic bound with a thin exceptional set -/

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

theorem split_square (mb : MeasurableSet bad) (fb : volume bad ≠ ⊤)
    (fd : volume D ≠ ⊤) (mf : AEStronglyMeasurable f (volume.restrict D))
    (bound : ∀ᵐ z ∂volume.restrict D, ‖f z‖ ≤ a)
    (off : ∀ᵐ z ∂volume.restrict D, z ∉ bad → ‖f z‖ ≤ b₀) :
    MemLp f 2 (volume.restrict D) ∧
      (∫ z in D, ‖f z‖^2) ≤ a^2 * volume.real bad + b₀^2 * volume.real D := by
  let F := bad.indicator (fun _ : Space => a^2)
  have hi : Integrable F volume := (integrable_indicator_iff mb).mpr (integrableOn_const fb)
  have ij : IntegrableOn (fun _ => b₀^2) D := integrableOn_const fd
  have h := (hi.integrableOn (s:=D)).add ij
  have u : ∀ᵐ z ∂volume.restrict D, ‖f z‖^2 ≤ F z + b₀^2 := by
    filter_upwards [bound,off] with z b j
    by_cases e : z ∈ bad
    · rw [show F z = a^2 from indicator_of_mem e _]
      exact (pow_le_pow_left₀ (norm_nonneg _) b 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    rw [show F z = 0 from indicator_of_notMem e _,zero_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (j e) 2
  have i : Integrable (fun z => ‖f z‖^2) (volume.restrict D) := by
    apply h.mono' (mf.norm.pow 2)
    filter_upwards [u] with z hz
    change ‖‖f z‖^2‖ ≤ F z + b₀^2
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm mf).mpr i,(integral_mono_ae i h u).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hi.integrableOn ij,setIntegral_const,smul_eq_mul,mul_comm (volume.real D)]
  have pf : 0 ≤ᵐ[volume] F :=
    ae_of_all _ fun _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  apply add_le_add_left
  refine (setIntegral_le_integral hi pf).trans_eq ?_
  rw [show F = bad.indicator (fun _ => a^2) from rfl,integral_indicator mb,
    setIntegral_const,smul_eq_mul,mul_comm]

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
