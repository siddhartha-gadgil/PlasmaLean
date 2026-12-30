/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapChain
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapFrame

/-! # The degree-one transverse component of angular diffusion -/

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

open AngleTest Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic

namespace Lap

theorem separated (p a b : Space) (c d : ℝ) (f : ℝ → ℝ) (F : Space → ℝ)
    (g : ContDiffAt ℝ 2 f ⟪p,b⟫)
    (h : ∀ u, ‖u‖ = ‖p‖ → F u = c + d*⟪u,a⟫*f ⟪u,b⟫)
    (i : Fin 3) :
    deriv (deriv (curve F i p)) 0 =
      d * (deriv (deriv (curve (linear a) i p)) 0 * f ⟪p,b⟫ +
        deriv f ⟪p,b⟫ * (2 * (rot i (linear a) p * rot i (linear b) p) +
          ⟪p,a⟫ * deriv (deriv (curve (linear b) i p)) 0) +
        ⟪p,a⟫ * deriv (deriv f) ⟪p,b⟫ * (rot i (linear b) p)^2) := by
  have w : curve F i p =
      fun x => c + d * curve (linear a) i p x * f (curve (linear b) i p x) := by
    ext x
    apply h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Bath.turn_norm_sq x (i,true) p)
  have s (v : Space) : ContDiff ℝ 2 (curve (linear v) i p) :=
    AngleTest.smooth ((linear_smooth _).of_le (by simp)) _ _
  have j : ContDiffAt ℝ 2 f (curve (linear b) i p 0) := by rw [zero]; exact g
  rw [w,second c d (s a) (s b) j,zero,zero]
  change _ = d * (deriv (deriv (curve (linear a) i p)) 0 * f (linear b p) +
    deriv f (linear b p) * (2 * (rot i (linear a) p * rot i (linear b) p) +
      linear a p * deriv (deriv (curve (linear b) i p)) 0) +
    linear a p * deriv (deriv f) (linear b p) * (rot i (linear b) p)^2)
  unfold rot
  ring

theorem transverse (p a b : Space) (c d : ℝ) (f : ℝ → ℝ) (F : Space → ℝ)
    (o : ⟪a,b⟫ = 0) (w : ‖p‖ * ‖b‖ = 1)
    (g : ContDiffAt ℝ 2 f ⟪p,b⟫) (h : ∀ u, ‖u‖ = ‖p‖ → F u = c + d*⟪u,a⟫*f ⟪u,b⟫) :
    AngleTest.lap F p = d * ⟪p,a⟫ * meridian 0 f ⟪p,b⟫ := by
  rw [AngleTest.lap]
  simp_rw [separated p a b c d f F g h]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    orthogonal p a b o,normal_sq p b w]
  change d * (AngleTest.lap (linear a) p * f ⟪p,b⟫ +
      deriv f ⟪p,b⟫ * (2 * (-⟪p,a⟫ * ⟪p,b⟫) + ⟪p,a⟫ * AngleTest.lap (linear b) p) +
      ⟪p,a⟫ * deriv (deriv f) ⟪p,b⟫ * (1 - ⟪p,b⟫^2)) = _
  rw [linear_lap,linear_lap,meridian]
  simp
  ring

end Lap

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
