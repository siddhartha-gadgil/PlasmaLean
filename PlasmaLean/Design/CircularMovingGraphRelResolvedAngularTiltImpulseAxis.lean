/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltImpulse

/-! # Directing a correction along the light ray -/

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

def Regular (b : Kernel) : Prop :=
  ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Space × Space => b z.1 i z.2.1 z.2.2)

theorem Regular.slice (s : Regular b) (ξ : ℝ) (i : Fin 6) :
    ContDiff ℝ 2 (Function.uncurry (b ξ i)) :=
  ((s i).of_le (by simp : (2:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp (contDiff_const.prodMk contDiff_id)

theorem factor_smooth (pm : ∀ i, 0 < m i) (i : Fin 6) :
    ContDiff ℝ 2 (Function.uncurry (factor m i)) := by
  have v : ContDiff ℝ 2 (V (m i)) := (V_smooth (pm i)).of_le (by simp)
  exact contDiff_const.add ((v.comp contDiff_snd).inner ℝ contDiff_fst)

theorem axis_smooth (pm : ∀ i, 0 < m i) : Smooth (axis m) :=
  fun i => (factor_smooth pm i).smul contDiff_fst

theorem directed_smooth (pm : ∀ i, 0 < m i) (s : Regular b) (ξ : ℝ) :
    Smooth (directed m b ξ) :=
  fun i => (s.slice ξ i).smul (axis_smooth pm i)

theorem directed_normal (pm : ∀ i, 0 < m i) (b : Kernel) (ξ : ℝ) (i : Fin 6) (w : Ray) :
    normal m (directed m b ξ) i w = b ξ i w := by
  ext p
  have l := doppler (pm i) w p
  rw [direction_ray] at l
  have j := mem_sphere_zero_iff_norm.mp w.property
  rw [normal,direction_ray,directed,axis,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,j,factor]
  field_simp

theorem directed_tangent (m : Fin 6 → ℝ) (b : Kernel) (ξ : ℝ) (i : Fin 6) (p w : Space) :
    tangent m (directed m b ξ) i p w = b ξ i w p • tangent m (axis m) i p w := by
  unfold tangent normal directed
  rw [real_inner_smul_left,mul_div_assoc,mul_smul,smul_sub]

theorem factor_bound (pm : ∀ i, 0 < m i) (i : Fin 6) (w : Ray) (p : Space) :
    |factor m i w p| ≤ 2 := by
  refine (abs_add_le ..).trans ?_
  have h := abs_real_inner_le_norm (V (m i) p) (w:Space)
  rw [mem_sphere_zero_iff_norm.mp w.property,mul_one] at h
  rw [abs_one]
  linarith [sublight (pm i) p]


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
