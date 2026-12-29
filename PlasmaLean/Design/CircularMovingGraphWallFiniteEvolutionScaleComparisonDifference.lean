/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonBuffer

/-! # Combining physical deviations from the same reference state -/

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

variable {E H : Type} [NormedAddCommGroup E] [NormedAddCommGroup H]
    {U V a : ℝ} {f : Space → E} {g j : Space → H}

theorem shrink (u : MeteredRun.SquareBound univ L V g) (p : 0 < L) (D : Set Space) :
    MeteredRun.SquareBound D L V g := by
  rw [MeteredRun.SquareBound,Measure.restrict_univ] at u
  obtain ⟨m,k⟩ := u
  have hi := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m
  exact ⟨m.restrict _,(div_le_div_of_nonneg_right
    (setIntegral_le_integral hi (ae_of_all _ (fun _ => sq_nonneg _))) (by positivity)).trans k⟩

theorem difference (p : 0 < L) (h : MeteredRun.SquareBound D L V g) (u : MeteredRun.SquareBound D L U f)
    {A : E → H} (c : Continuous A) (b : ∀ y, ‖A y‖ ≤ a * ‖y‖)
    (q : ∀ᵐ z ∂volume.restrict D, j z = g z - A (f z)) :
    MeteredRun.SquareBound D L (2 * (V + a^2 * U)) j := by
  let μ := volume.restrict D
  have mf := u.1.aestronglyMeasurable
  have mg := h.1.aestronglyMeasurable
  have mj : AEStronglyMeasurable j μ :=
    (mg.sub (c.comp_aestronglyMeasurable mf)).congr
      (show (g - A ∘ f) =ᵐ[μ] j from q.mono fun _ hz => hz.symm)
  have ig := (memLp_two_iff_integrable_sq_norm mg).mp h.1
  have jf := (memLp_two_iff_integrable_sq_norm mf).mp u.1
  have v : Integrable (fun z => 2*(‖g z‖^2 + a^2*‖f z‖^2)) μ :=
    (ig.add (jf.const_mul _)).const_mul _
  have t : ∀ᵐ z ∂μ, ‖j z‖^2 ≤ 2*(‖g z‖^2 + a^2*‖f z‖^2) := by
    filter_upwards [q] with z e
    have r := (norm_sub_le (g z) _).trans (add_le_add (le_refl _) (b (f z)))
    rw [e]
    apply (pow_le_pow_left₀ (norm_nonneg _) r 2).trans
    nlinarith [sq_nonneg (‖g z‖ - a*‖f z‖)]
  have i : Integrable (fun z => ‖j z‖^2) μ := by
    apply v.mono' (mj.norm.pow 2)
    filter_upwards [t] with z hz
    change ‖‖j z‖^2‖ ≤ _
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  refine ⟨(memLp_two_iff_integrable_sq_norm mj).mpr i,
    (div_le_div_of_nonneg_right (integral_mono_ae i v t) (by positivity)).trans ?_⟩
  rw [integral_const_mul,integral_add ig (jf.const_mul _),integral_const_mul]
  have z := mul_le_mul_of_nonneg_left
    (add_le_add h.2 (mul_le_mul_of_nonneg_left u.2 (sq_nonneg a))) (by norm_num : (0:ℝ) ≤ 2)
  convert z using 1 <;> ring

end Bulk
end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
