/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedPlan

/-! # The scale corrected phase equation -/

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
theorem estimate (h : Profile X) (k : Budget b L hi K) (p : 0 ≤ K)
    (m : ∀ i, 0 ≤ α i) (q : 0 < y) (pt : t ∈ Ioc (0:ℝ) 1) (g : 0 < γ)
    (l : y*(t+γ) ≤ T) {d : BalancedPulse b W S w Λ L F hi (clock α)} {n : ℕ}
    (a : Prepared d₀ X T η γ t y d n) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
    let f := d.evolution.run n
    let Z := Angular.size (Angular.discrepancy f.f (witness d₀ α y X γ) s)
    Angular.Bound (Angular.defect f.source (clock α) masses (electricField d n)
      (magneticField d n) (d.evolution.ε n) f.f (witness d₀ α y X γ) s)
      ((2*K+5)*η + K*Z) := by
  intro f Z
  have v : y*(s+γ) ∈ Icc (0:ℝ) T :=
    ⟨mul_nonneg q.le (add_nonneg hs.1.le g.le),
      (mul_le_mul_of_nonneg_left (add_le_add_left hs.2.le γ) q.le).trans l⟩
  have u : s ∈ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right pt.2 hs
  have r : s ∈ Icc (0:ℝ) 10 := Icc_subset_Icc_right (by norm_num)
    (Ioo_subset_Icc_self u)
  have z := f.full.evolution.box s r
  obtain ⟨c,j⟩ := a.phase s hs _ v
  let C := scattering d₀ (Exposure.moving d₀ y (s+γ))
  have J := witness_collision d₀ k p g q.le (Ioo_subset_Icc_self u) d n
    (Sample.initial_square z) (a.trunc s (Ioo_subset_Icc_self u)) (a.close s hs) c
  have G : Angular.Bound (C - transport d₀ (Exposure.moving d₀ y (s+γ)) -
      forced X (y*(s+γ)) + (y⁻¹ • jump (clock α) (d.evolution.ε n) (X (y*(s+γ))) -
        lap (X (y*(s+γ))))) (2*η) := by
    unfold C
    rw [moving_eq]
    exact (a.jump _ v).congr
      (((source_ae d₀ v.1).sub EventuallyEq.rfl).add EventuallyEq.rfl)
  rw [witness_defect d₀ m h g q u _ _ _ _ C]
  refine ((((J.add G).add (a.orbit s hs)).sub (a.magnetic s hs)).sub j).mono ?_
  unfold Z f
  exact le_of_eq (by ring)

end Mixed


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
