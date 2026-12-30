/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureStream

/-! # The exact residual identity for the six-species comparison -/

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


variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ}

open Discrepancy.Comparison

variable {Q : ℝ → Cell → Cell} {ρ M₀ N P : ℝ}
    {a : Rel.Mild.Source (charges (chargeUnit ε)) 10 ρ M₀ N P Q}

theorem witness_defect (h : Profile X) (p : 0 < γ) (q : 0 < y)
    (u : s ∈ Ioo (0:ℝ) 1) (D H : Flight.Field)
    (δ : ℝ) (f : ℝ → Species.Total) (C : Species.Phase → ℝ) :
    let r := y*(s+γ)
    let A := advect (chargeUnit ε) (D.val s) (H.val s)
    let U := moving d₀ y (s+γ)
    let P := advect (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) U
    Angular.defect a (clock y) masses D H δ f (witness d₀ y X γ) s =
      (collision a s (f s) - C) + (C - P - forced X r) +
      (jump (clock y) δ U - speedAt d₀ y (s+γ)) -
      (A U - P) + (y⁻¹ • jump (clock y) δ (X r) - lap (X r)) -
      y⁻¹ • A (X r) := by
  intro r A U P
  rw [Angular.defect,witness_stream d₀ h p q u,witness_eval d₀ p (Ioo_subset_Icc_self u),
    corrected,jump_linear]
  unfold A P U r collision Discrepancy.Comparison.reaction
  abel

theorem witness_estimate {K : ℝ} (h : Profile X) (p : 0 < γ) (q : 0 < y)
    (u : s ∈ Ioo (0:ℝ) 1) (D H : Flight.Field)
    (δ : ℝ) (f : ℝ → Species.Total) (C : Species.Phase → ℝ) :
    let r := y*(s+γ)
    let A := advect (chargeUnit ε) (D.val s) (H.val s)
    let U := moving d₀ y (s+γ)
    let P := advect (chargeUnit ε) 0 (LaunchStress.magnetic v w Λ) U
    let Z := Angular.size (Angular.discrepancy f (witness d₀ y X γ) s)
    Angular.Bound (collision a s (f s) - C) (K*Z + 2*K*η) →
    Angular.Bound (C - P - forced X r) η →
    Angular.Bound (jump (clock y) δ U - speedAt d₀ y (s+γ)) η →
    Angular.Bound (A U - P) η →
    Angular.Bound (y⁻¹ • jump (clock y) δ (X r) - lap (X r)) η →
    Angular.Bound (y⁻¹ • A (X r)) η →
    Angular.Bound (Angular.defect a (clock y) masses D H δ f (witness d₀ y X γ) s)
      ((2*K+5)*η + K*Z) := by
  intro r A U P Z J G c j w l
  rw [witness_defect d₀ h p q u D H δ f C]
  exact (((((J.add G).add c).sub j).add w).sub l).mono (by ring_nf; exact le_rfl)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
