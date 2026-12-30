/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumProjectedUltra

/-! # Compactness of directional observations as bilinear forms -/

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

namespace Helium

namespace Sampling

variable {D : ℕ → Set Space} {e : ℕ → Space}

theorem probe_le {v : Space} (D : Set Space) (n : ‖v‖ = 1) (X : MaxwellGroup.State) :
    ‖Sensor.probe D v X‖ ≤ ‖X‖ := by
  have p := project.le_of_opNorm_le electric_projection X
  rw [one_mul] at p
  exact (probe_bound D v n X).trans p

def form (D : ℕ → Set Space) (e : ℕ → Space) (n : ℕ) (X Y : MaxwellGroup.State) :=
  ⟪Sensor.probe (D n) (e n) X,Sensor.probe (D n) (e n) Y⟫

theorem compact_form (D : ℕ → Set Space) (e : ℕ → Space) (p : ∀ n, ‖e n‖ = 1) :
    ∃ B : Energy, ∀ X Y : MaxwellGroup.State, Tendsto (fun n => form D e n X Y) along (𝓝 (B X Y)) := by
  have h (X Y : MaxwellGroup.State) (n : ℕ) : |form D e n X Y| ≤ ‖X‖*‖Y‖ :=
    (abs_real_inner_le_norm ..).trans <| mul_le_mul (probe_le _ (p n) X)
      (probe_le _ (p n) Y) (norm_nonneg _) (norm_nonneg _)
  choose b m t using fun X Y => compact_real (h X Y)
  let L : MaxwellGroup.State →ₗ[ℝ] MaxwellGroup.State →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ b
      (fun X Y Z => tendsto_nhds_unique (t _ _)
        (((t X Z).add (t Y Z)).congr' (Eventually.of_forall fun n => by
          simp only [form,map_add,inner_add_left])))

      (fun a X Y => tendsto_nhds_unique (t _ _)
        (((t X Y).const_smul a).congr' (Eventually.of_forall fun n => by
          simp only [form,map_smul,real_inner_smul_left,smul_eq_mul])))
      (fun X Y Z => tendsto_nhds_unique (t _ _)
        (((t X Y).add (t X Z)).congr' (Eventually.of_forall fun n => by
          simp only [form,map_add,inner_add_right])))
      (fun a X Y => tendsto_nhds_unique (t _ _)
        (((t X Y).const_smul a).congr' (Eventually.of_forall fun n => by
          simp only [form,map_smul,real_inner_smul_right,smul_eq_mul])))
  have u (X Y : MaxwellGroup.State) : ‖L X Y‖ ≤ 1*‖X‖*‖Y‖ := by
    rw [one_mul,Real.norm_eq_abs]
    exact m X Y
  exact ⟨L.mkContinuous₂ 1 u,t⟩

end Sampling

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
