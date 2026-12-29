/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonMeasured

/-! # Exact pressure matching is impossible for a nonzero radial pulse -/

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

variable {x : Rel.Kernel.Zone w.a c 1} {y : Rel.Kernel.Zone w.a c 0.9}
    {p : Parameters} {P₀ R N Q l M tol : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun w.v w.H x y perm p P₀ R N Q l s (fun i z => α i/z^3) w.W M Λ tol}

variable (h : Box w D ρ σ (SI.light*Λ) T ε η k C P) (g : w.Protected r)
include h g

theorem defect (o : IsOpen D) (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' D), ∀ X : Space, ‖X‖ = 1 →
      SI.light*Λ * |r.stressSI t X X z - pressure P t z| ∈
        Icc (512696.52288 * (1/16) * |k| * t) (512696.52288 * 240 * |k| * t) := by
  have a := h.1.length
  obtain ⟨δ,b,m⟩ := h.2.2.2
  have o' : MeasurableSet (Dilation.back (SI.light*Λ) ⁻¹' D) :=
    o.measurableSet.preimage (by unfold Dilation.back; fun_prop)
  filter_upwards [Comparison.stress h g o ht,ae_restrict_mem o'] with z e hz X hx
  have u := (b.point h.1 h.2.1 m ht hz).2.2.1
  have p := le_trans (by norm_num : (0:ℝ) ≤ 1/16) u.1
  have w := congrArg abs (e X X)
  simp only [real_inner_self_eq_norm_sq,hx,one_pow,mul_one,abs_mul,
    abs_of_pos a,abs_of_nonneg p,abs_of_nonneg ht.1,
    abs_of_pos (by norm_num : (0:ℝ) < 512696.52288)] at w
  rw [w]
  have m (r s : ℝ) (e : r ≤ s) :
      512696.52288 * r * |k| * t ≤ 512696.52288 * s * |k| * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e (by norm_num)) (abs_nonneg _)) ht.1
  exact ⟨m _ _ u.1,m _ _ u.2⟩

theorem excludes_matching (o : IsOpen D) (ht : t ∈ Ioc (0:ℝ) 10) :
    ∀ᵐ z ∂volume.restrict (Dilation.back (SI.light*Λ) ⁻¹' D), ∀ X : Space, ‖X‖ = 1 →
      r.stressSI t X X z ≠ pressure P t z := by
  have n : k ≠ 0 := fun q => h.1.active (by rw [q,zero_div])
  have u : 0 < 512696.52288 * (1/16) * |k| * t :=
    mul_pos (mul_pos (by norm_num) (abs_pos.mpr n)) ht.1
  filter_upwards [defect h g o (Ioc_subset_Icc_self ht)] with z e X hx f
  have y := u.trans_le (e X hx).1
  rw [f,sub_self,abs_zero,mul_zero] at y
  exact (lt_irrefl _) y

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
