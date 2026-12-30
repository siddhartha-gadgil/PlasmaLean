/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureCylinder

/-! # Discrete jump convergence on a uniform exposure annulus -/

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


variable {X Y : ℝ → Species.Phase → ℝ} {y T η : ℝ}

def clock (y : ℝ) (i : Fin 6) (r : ℝ) := primary y i/r^3

theorem primary_pos (p : 0 ≤ y) (i : Fin 6) : 0 ≤ primary y i := by
  unfold primary
  split <;> simp [p]

theorem primary_mul (y : ℝ) (i : Fin 6) (r : ℝ) :
    primary y i/r^3 = y*(primary 1 i/r^3) := by
  unfold primary
  split <;> ring

theorem Profile.pointwise (h : Profile X) (s : ℝ) (z : Species.Phase) :
    Tendsto (fun δ => jump (clock 1) δ (X s) z) (𝓝[>] (0:ℝ)) (𝓝 (lap (X s) z)) :=
  Bath.AngleTest.pointwise (h.fiber s z.1 z.2.1) _
    (cubic_nonneg primary_nonneg _ _ (norm_nonneg _))

theorem Profile.lap_meas (h : Profile X) (s : ℝ) : Measurable (lap (X s)) :=
  measurable_of_tendsto_metrizable' (𝓝[>] (0:ℝ)) (f:=fun δ => jump (clock 1) δ (X s))
    (fun δ => jump_meas (cubic_measurable _) δ (h.test s).continuous.measurable)
      (tendsto_pi_nhds.mpr (h.pointwise s))

theorem Profile.off (h : Profile X) {z : Species.Phase} (s : ℝ)
    (e : ∀ p, ‖p‖ = ‖z.2.2‖ → X s (z.1,z.2.1,p) = 0) :
    lap (X s) z = 0 := by
  have k : Tendsto (fun δ => jump (clock 1) δ (X s) z) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun δ => (jump_zero _ _ e).symm)
  exact tendsto_nhds_unique (h.pointwise s z) k

theorem Profile.lap_slice (h : Profile X) (i : Fin 6) {ρ : ℝ}
    (r : 0 < ρ) (R T : ℝ) (p : 0 ≤ y) (e : 0 < η) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) T, ∀ x ∈ closedBall (0:Space) R,
      ∀ q : Space, ‖q‖ ∈ Icc ρ R →
      |jump (clock y) δ (X s) (x,i,q) - y * lap (X s) (x,i,q)| ≤ η := by
  let f (z : ℝ × Space) (q : Space) := X z.1 (z.2,i,q)
  have c : ContDiff ℝ 2 (Function.uncurry f) :=
    ((h.smooth i).comp (show ContDiff ℝ ∞ (fun z : (ℝ × Space) × Space =>
      (z.1.1,z.1.2,z.2)) by fun_prop)).of_le (by simp)
  obtain ⟨u,j,k⟩ := Pulse.Retarded.Tilt.operator_uniform f _
    ((isCompact_Icc (a:=(0:ℝ)) (b:=T)).prod (isCompact_closedBall (0:Space) R))
    (L:=R) r (primary_pos p i) (fun _ _ _ _ => c.contDiffAt) η e
  filter_upwards [Ioc_mem_nhdsGT j] with δ a s b x l q o
  have m := k δ a (s,x) ⟨b,l⟩ q o
  rw [primary_mul, mul_assoc] at m
  unfold Angular.jump clock lap
  rw [primary_mul y]
  exact m


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
