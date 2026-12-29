/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHeatLip
public import PlasmaLean.Design.CircularMovingGraphRelWithdrawalPulse

/-! # Uniform errors in all physical heat channels before length is chosen -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal

variable {τ β c e M w Λ L F t A B C : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S₀ : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b₀ : Family J x e M 10} {U : ℝ → Space → Cell}

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)

variable {f : Cell → ℝ} {P : Parameters} {s : Sensors}

theorem Controlled.compare (l : Controlled b₀.P (gate b₀ hi) L f)
    (m : Operation.Meter b₀.P (b₀.P.A+10*b₀.N) L A f)
    (rad : Radials b₀ y L hi) :
    ∃ K ≥ (0:ℝ), ∀ {w Λ : ℝ} {S₀ : ℝ → Ray.MatrixField} {W} {rate}
      (d : BalancedPulse b₀ W S₀ w Λ L F hi rate) {U B}, Trace d.profile d.evolution U →
      Compared U x y Λ B → ∀ t ∈ Icc (0:ℝ) 10,
        ReadGap (fun z => f (U t z)) (fun z => f (sharpCells x y Λ t z)) (K*B) := by
  obtain ⟨K,p,j⟩ := l
  refine ⟨K,p,?_⟩
  intro w Λ S₀ W rate d U B tr c t ht
  have h : Measurable (Function.uncurry (fun t z => f (U t z))) := by
    simpa only [one_mul] using (m.bounded (Operation.cells_of_traces b₀.box tr) 1).meas
  have q : Measurable (fun z => f (U t z)) :=
    h.comp (show Measurable (fun z : Space => (t,z)) from measurable_const.prodMk measurable_id)
  apply c.read ht p q.aestronglyMeasurable (Sharp.integrable x y f t d.length m.vacuum)
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact j _ _ (rad.covered d tr t z) (rad.sharp_covered ht Λ z)

theorem deposit (b : Calibrated) (s : Sensors) (P : Parameters) (L : ℝ) :
    Controlled P s L (Operation.deposit b) :=
  ⟨_,NNReal.coe_nonneg (Stability.alphaCost s b),fun _ _ h k => Stability.alpha_lip h k b⟩

theorem events (b : Calibrated) (s : Sensors) (P : Parameters) (L : ℝ) :
    Controlled P s L (Operation.events b P) :=
  ⟨_,NNReal.coe_nonneg (Stability.cost s b P 1),fun _ _ h k => Stability.event_lip h k b⟩

end Removal

end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
