/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObservePlan

/-! # Comparison with the release profile frozen on the observation scale -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

variable {y : ℝ} {α : Fin 6 → ℝ}

theorem witness_collision (k : Budget b L hi K) (p : 0 ≤ K)
    (h : 0 < γ) (hs : s ∈ Icc (0:ℝ) 1)
    (d : BalancedPulse b W S w Λ L F hi (Mixed.clock α)) (n : ℕ)
    (a : MemLp (⇑((d.evolution.run n).f s)) 2 Species.ν)
    (c : Truncated L ((d.evolution.run n).f s))
    (z : Angular.Bound (Mixed.moving d₀ α (s+γ) - orbit d₀ 0) η)
    (l : Angular.Bound (y⁻¹ • X (y*(s+γ))) η) :
    let f := (d.evolution.run n).f
    let C := scattering d₀ (orbit d₀ 0)
    let Z := Angular.size (Angular.discrepancy f (Mixed.witness d₀ α y X γ) s)
    Angular.Bound (collision (d.evolution.run n).source s (f s) - C)
      (K*Z + 2*K*η) := by
  intro f C Z
  have v : (0:ℝ) ≤ 0 := le_rfl
  have e := orbit_input d₀ v
  have m := (orbit_seed d₀ v).sensors
  unfold C Z
  rw [Angular.discrepancy,Mixed.witness_eval _ h hs,Mixed.corrected]
  exact Angular.Cost.feedback k p _ a e.mem c e.truncated
    (collision_fixed _ m _ _ _) (z.congr (EventuallyEq.rfl.sub e.ae.symm)) l

theorem estimate (h : Profile X) (k : Budget b L hi K) (p : 0 ≤ K)
    (m : ∀ i, 0 ≤ α i) (q : 0 < y) (pt : t ∈ Ioc (0:ℝ) 1) (g : 0 < γ)
    (l : y*(t+γ) ≤ T) {d : BalancedPulse b W S w Λ L F hi (Mixed.clock α)} {n : ℕ}
    (a : Prepared d₀ X T η γ t y d n) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :
    let f := d.evolution.run n
    let Z := Angular.size (Angular.discrepancy f.f (Mixed.witness d₀ α y X γ) s)
    Angular.Bound (Angular.defect f.source (Mixed.clock α) masses (electricField d n)
      (magneticField d n) (d.evolution.ε n) f.f (Mixed.witness d₀ α y X γ) s)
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
  let C := scattering d₀ (orbit d₀ 0)
  have J := witness_collision d₀ k p g (Ioo_subset_Icc_self u) d n
    (Sample.initial_square z) (a.trunc s (Ioo_subset_Icc_self u)) (a.close s hs) c
  have G : Angular.Bound (C - transport d₀ (orbit d₀ 0) -
      forced X (y*(s+γ)) + (y⁻¹ • jump (Mixed.clock α) (d.evolution.ε n) (X (y*(s+γ))) -
        lap (X (y*(s+γ))))) (2*η) := by
    unfold C
    exact (a.jump _ v).congr
      (((source_ae d₀ (le_refl 0)).sub EventuallyEq.rfl).add EventuallyEq.rfl)
  have W := ((((J.add G).add (a.mismatch s hs)).sub (a.magnetic s hs)).sub j)
  rw [Mixed.witness_defect d₀ m h g q u _ _ _ _ C]
  unfold Z f
  convert W using 1
  · unfold driftAt
    abel
  ring

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
