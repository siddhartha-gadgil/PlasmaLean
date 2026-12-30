/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularReadingLinear

/-! # Uniform directional minima on compact rate rectangles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)



theorem probe_nonzero (m : MeasurableSet D)
    (h : ∃ᵐ z ∂volume, z ∈ D ∧ ⟪e,readE (A z)⟫ ≠ 0) : probe D e A ≠ 0 := by
  intro q
  have i : ∀ᵐ z ∂volume.restrict D, ⟪e,readE (A z)⟫ = 0 := by
    filter_upwards [probe_ae D e A,Lp.coeFn_zero ℝ 2 (volume.restrict D)] with z k b
    rw [q,b,Pi.zero_apply] at k
    exact k.symm
  apply h
  filter_upwards [(ae_restrict_iff' m).mp i] with z j u
  exact u.2 (j u.1)

theorem positive_minimum {R : ℝ} (p : 0 ≤ R) {F : Space × ℝ × ℝ → ℝ}
    (f : Continuous F)
    (u : ∀ (e : Space), ‖e‖ = 1 → ∀ s ∈ Icc (0:ℝ) R, ∀ t ∈ Icc (0:ℝ) R, 0 < F (e,s,t)) :
    ∃ m > (0:ℝ), ∀ (e : Space), ‖e‖ = 1 → ∀ s ∈ Icc (0:ℝ) R, ∀ t ∈ Icc (0:ℝ) R,
      m ≤ F (e,s,t) := by
  let X := sphere (0:Space) 1 ×ˢ Icc (0:ℝ) R ×ˢ Icc (0:ℝ) R
  have c : IsCompact X := (isCompact_sphere _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have h : X.Nonempty :=
    ⟨(Layer.axis 0,0,0),mem_sphere_zero_iff_norm.mpr (Layer.unit_axis _),⟨le_rfl,p⟩,⟨le_rfl,p⟩⟩
  obtain ⟨z,q,j⟩ := c.exists_isMinOn h f.continuousOn
  refine ⟨F z,u z.1 (mem_sphere_zero_iff_norm.mp q.1) _ q.2.1 _ q.2.2,?_⟩
  intro e n s a t b
  exact j (show (e,s,t) ∈ X from ⟨mem_sphere_zero_iff_norm.mpr n,a,b⟩)

set_option maxHeartbeats 500000 in
theorem minimum {R : ℝ} (p : 0 ≤ R)
    (u : ∀ (e : Space), ‖e‖ = 1 → ∀ s ≥ (0:ℝ), ∀ t ≥ (0:ℝ), probe D e (affine d s t) ≠ 0) :
    ∃ m > (0:ℝ), ∀ (e : Space), ‖e‖ = 1 → ∀ s ∈ Icc (0:ℝ) R, ∀ t ∈ Icc (0:ℝ) R,
      m ≤ price D e (affine d s t) := by
  let F := fun z : Space × ℝ × ℝ => price D z.1 (affine d z.2.1 z.2.2)
  have f : Continuous F := by
    have g : Continuous (fun z : Space × ℝ × ℝ => (z.1,affine d z.2.1 z.2.2)) := by
      unfold affine
      fun_prop
    have y := (price_continuous D).comp g
    simp only [Function.comp_def] at y
    exact y
  exact positive_minimum p f fun e i s q t b =>
    price_pos _ _ (u e i s q.1 t b.1)

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
