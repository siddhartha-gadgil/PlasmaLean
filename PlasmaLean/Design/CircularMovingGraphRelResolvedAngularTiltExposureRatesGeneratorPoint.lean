/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRates
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedJump

/-! # Pointwise and uniform shell convergence for every fixed vector of angular rates -/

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


namespace Exposure


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

variable {X : ℝ → Species.Phase → ℝ} {y T η : ℝ}

theorem generator_point (h : Profile X) (m : ∀ i, 0 ≤ α i) (s : ℝ) (z : Species.Phase) :
    Tendsto (fun δ => jump (Mixed.clock α) δ (X s) z) (𝓝[>] (0:ℝ))
      (𝓝 (generator α (X s) z)) :=
  Bath.AngleTest.pointwise (h.fiber s z.1 z.2.1) _
    (cubic_nonneg m _ _ (norm_nonneg _))

theorem generator_meas (h : Profile X) (m : ∀ i, 0 ≤ α i) (s : ℝ) :
    Measurable (generator α (X s)) :=
  measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ))
    (f:=fun δ => jump (Mixed.clock α) δ (X s))
    (fun δ => jump_meas (cubic_measurable _) δ (h.test s).continuous.measurable)
      (tendsto_pi_nhds.mpr (generator_point h m s))

theorem generator_off (h : Profile X) (m : ∀ i, 0 ≤ α i) {z : Species.Phase} (s : ℝ)
    (e : ∀ p, ‖p‖ = ‖z.2.2‖ → X s (z.1,z.2.1,p) = 0) :
    generator α (X s) z = 0 := by
  have k : Tendsto (fun δ => jump (Mixed.clock α) δ (X s) z) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun δ => (jump_zero _ _ e).symm)
  exact tendsto_nhds_unique (generator_point h m s z) k

theorem generator_slice (h : Profile X) (i : Fin 6) {ρ : ℝ}
    (r : 0 < ρ) (R T : ℝ) (m : ∀ i, 0 ≤ α i) (e : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) T, ∀ x ∈ closedBall (0:Space) R,
      ∀ q : Space, ‖q‖ ∈ Icc ρ R →
      |jump (Mixed.clock α) δ (X s) (x,i,q) - generator α (X s) (x,i,q)| ≤ η := by
  let f (z : ℝ × Space) (q : Space) := X z.1 (z.2,i,q)
  have c : ContDiff ℝ 2 (Function.uncurry f) :=
    ((h.smooth i).comp (show ContDiff ℝ ∞ (fun z : (ℝ × Space) × Space =>
      (z.1.1,z.1.2,z.2)) by fun_prop)).of_le (by simp)
  obtain ⟨u,j,k⟩ := Pulse.Retarded.Tilt.operator_uniform f _
    ((isCompact_Icc (a:=(0:ℝ)) (b:=T)).prod (isCompact_closedBall (0:Space) R))
    (L:=R) r (m i) (fun _ _ _ _ => c.contDiffAt) η e
  filter_upwards [Ioc_mem_nhdsGT j] with δ a s b x l q o
  exact k δ a (s,x) ⟨b,l⟩ q o

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
