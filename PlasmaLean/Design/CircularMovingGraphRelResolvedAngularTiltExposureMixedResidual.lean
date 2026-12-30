/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedWitness

/-! # Separating the moving release from the trial residual -/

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


namespace Mixed

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

open Discrepancy.Comparison
theorem witness_collision (k : Budget b L hi K) (p : 0 ≤ K)
    (h : 0 < γ) (u : 0 ≤ y) (hs : s ∈ Icc (0:ℝ) 1)
    (d : BalancedPulse b W S w Λ L F hi (clock α)) (n : ℕ)
    (a : MemLp (⇑((d.evolution.run n).f s)) 2 Species.ν)
    (c : Truncated L ((d.evolution.run n).f s))
    (z : Angular.Bound (moving d₀ α (s+γ) - Exposure.moving d₀ y (s+γ)) η)
    (l : Angular.Bound (y⁻¹ • X (y*(s+γ))) η) :
    let f := (d.evolution.run n).f
    let C := scattering d₀ (Exposure.moving d₀ y (s+γ))
    let Z := Angular.size (Angular.discrepancy f (witness d₀ α y X γ) s)
    Angular.Bound (collision (d.evolution.run n).source s (f s) - C)
      (K*Z + 2*K*η) := by
  intro f C Z
  have v := mul_nonneg u (add_nonneg hs.1 h.le)
  have e := orbit_input d₀ v
  have m := (orbit_seed d₀ v).sensors
  unfold C Z
  rw [Angular.discrepancy,witness_eval _ h hs,corrected,moving_eq]
  rw [moving_eq] at z
  exact Angular.Cost.feedback k p _ a e.mem c e.truncated
    (collision_fixed _ m _ _ _) (z.congr (EventuallyEq.rfl.sub e.ae.symm)) l

variable {Q : ℝ → Cell → Cell} {ρ M₀ N P : ℝ}
    {a : Rel.Mild.Source (charges (chargeUnit ε)) 10 ρ M₀ N P Q}

theorem witness_defect (z : ∀ i, 0 ≤ α i) (h : Profile X) (p : 0 < γ) (q : 0 < y)
    (u : s ∈ Ioo (0:ℝ) 1) (D H : Flight.Field)
    (δ : ℝ) (f : ℝ → Species.Total) (C : Species.Phase → ℝ) :
    let r := y*(s+γ)
    let A := advect (chargeUnit ε) (D.val s) (H.val s)
    let U := moving d₀ α (s+γ)
    let P := transport d₀ (Exposure.moving d₀ y (s+γ))
    Angular.defect a (clock α) masses D H δ f (witness d₀ α y X γ) s =
      (collision a s (f s) - C) + (C - P - forced X r + (y⁻¹ • jump (clock α) δ (X r) - lap (X r))) +
      (jump (clock α) δ U - speedAt d₀ α (s+γ)) -
      (A U - P) -
      y⁻¹ • A (X r) := by
  intro r A U P
  rw [Angular.defect,witness_stream d₀ z h p q u,witness_eval d₀ p (Ioo_subset_Icc_self u),
    corrected,jump_linear]
  unfold A P U r collision Discrepancy.Comparison.reaction
  abel

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
