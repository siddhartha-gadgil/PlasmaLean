/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposurePrepare

/-! # A phase defect bound independent of the tritium rate -/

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

def Consistent (X : ℝ → Species.Phase → ℝ) (T η : ℝ) :=
  ∀ s ∈ Icc (0:ℝ) T, Angular.Bound (⇑(source d₀ s) - forced X s) η

theorem source_bound (h : Consistent d₀ X T η) {s : ℝ} (a : y*s ∈ Icc (0:ℝ) T) :
    Angular.Bound (scattering d₀ (moving d₀ y s) -
      transport d₀ (moving d₀ y s) - forced X (y*s)) η := by
  rw [moving_eq]
  exact (h _ a).congr ((source_ae d₀ a.1).sub EventuallyEq.rfl)

theorem estimate (h : Profile X) (k : Budget b L hi K) (p : 0 ≤ K)
    (m : Consistent d₀ X T η) (q : 0 < y) (pt : t ∈ Ioc (0:ℝ) 1) (g : 0 < γ)
    (l : y*(t+γ) ≤ T) {d : BalancedPulse b W S w Λ L F hi (clock y)} {n : ℕ}
    (a : Prepared d₀ X T η γ t d n) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
    let f := d.evolution.run n
    let Z := Angular.size (Angular.discrepancy f.f (witness d₀ y X γ) s)
    Angular.Bound (Angular.defect f.source (clock y) masses (electricField d n)
      (magneticField d n) (d.evolution.ε n) f.f (witness d₀ y X γ) s)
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
  exact witness_estimate d₀ h g q u _ _ _ _ _
    (witness_collision d₀ k p g q.le (Ioo_subset_Icc_self u) d n
      (Sample.initial_square z) (a.trunc s (Ioo_subset_Icc_self u)) c)
    (source_bound d₀ m v) (a.orbit s hs) (a.magnetic s hs) (a.jump _ v) j


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
