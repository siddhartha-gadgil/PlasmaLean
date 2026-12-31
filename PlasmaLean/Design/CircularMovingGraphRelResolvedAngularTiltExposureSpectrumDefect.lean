/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumReady
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedDefect

/-! # Kinetic residual with two independent clocks and a variable source -/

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
namespace Spectrum

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {X : ℝ → Species.Phase → ℝ} {y T η γ : ℝ} {G : ℝ → PhaseHilbert}

open Discrepancy.Comparison

theorem witness_collision (k : Budget b L hi K) (p : 0 ≤ K)
    (h : 0 < γ) (u : 0 ≤ α 1) (hs : s ∈ Icc (0:ℝ) 1)
    (d : BalancedPulse b W S w Λ L F hi (Mixed.clock α)) (n : ℕ)
    (a : MemLp (⇑((d.evolution.run n).f s)) 2 Species.ν)
    (c : Truncated L ((d.evolution.run n).f s))
    (z : Angular.Bound (Mixed.moving d₀ α (s+γ) - Exposure.moving d₀ (α 1) (s+γ)) η)
    (l : Angular.Bound (y⁻¹ • X (y*(s+γ))) η) :
    let f := (d.evolution.run n).f
    let C := scattering d₀ (Exposure.moving d₀ (α 1) (s+γ))
    let Z := Angular.size (Angular.discrepancy f (Mixed.witness d₀ α y X γ) s)
    Angular.Bound (collision (d.evolution.run n).source s (f s) - C)
      (K*Z + 2*K*η) := by
  intro f C Z
  have v := mul_nonneg u (add_nonneg hs.1 h.le)
  have e := orbit_input d₀ v
  have m := (orbit_seed d₀ v).sensors
  unfold C Z
  rw [Angular.discrepancy,Mixed.witness_eval _ h hs,Mixed.corrected,moving_eq]
  rw [moving_eq] at z
  exact Angular.Cost.feedback k p _ a e.mem c e.truncated
    (collision_fixed _ m _ _ _) (z.congr (EventuallyEq.rfl.sub e.ae.symm)) l

theorem estimate (h : Profile X) (k : Budget b L hi K) (p : 0 ≤ K)
    (m : ∀ i, 0 ≤ α i) (q : 0 < y) (pt : t ∈ Ioc (0:ℝ) 1) (g : 0 < γ)
    (l : y*(t+γ) ≤ T) {d : BalancedPulse b W S w Λ L F hi (Mixed.clock α)} {n : ℕ}
    (a : Prepared d₀ G X T η γ t y d n) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t)
    {B : ℝ} (ha : dist (source d₀ (α 1*(s+γ))) (G (y*(s+γ))) ≤ B) :
    let f := d.evolution.run n
    let Z := Angular.size (Angular.discrepancy f.f (Mixed.witness d₀ α y X γ) s)
    Angular.Bound (Angular.defect f.source (Mixed.clock α) masses (electricField d n)
      (magneticField d n) (d.evolution.ε n) f.f (Mixed.witness d₀ α y X γ) s)
      ((2*K+5)*η + B + K*Z) := by
  intro f Z
  have v : y*(s+γ) ∈ Icc (0:ℝ) T :=
    ⟨mul_nonneg q.le (add_nonneg hs.1.le g.le),
      (mul_le_mul_of_nonneg_left (add_le_add_left hs.2.le γ) q.le).trans l⟩
  have u : s ∈ Ioo (0:ℝ) 1 := Ioo_subset_Ioo_right pt.2 hs
  have r : s ∈ Icc (0:ℝ) 10 := Icc_subset_Icc_right (by norm_num)
    (Ioo_subset_Icc_self u)
  have z := f.full.evolution.box s r
  obtain ⟨c,j⟩ := a.phase s hs _ v
  let C := scattering d₀ (Exposure.moving d₀ (α 1) (s+γ))
  have J := witness_collision d₀ k p g (m 1) (Ioo_subset_Icc_self u) d n
    (Sample.initial_square z) (a.trunc s (Ioo_subset_Icc_self u)) (a.close s hs) c
  have W : Angular.Bound (C - transport d₀ (Exposure.moving d₀ (α 1) (s+γ)) -
      forced X (y*(s+γ)) + (y⁻¹ • jump (Mixed.clock α) (d.evolution.ε n) (X (y*(s+γ))) -
        lap (X (y*(s+γ))))) (B+2*η) := by
    unfold C
    rw [moving_eq]
    have b := (difference_bound ha).add (a.jump _ v)
    rw [← add_assoc,sub_add_sub_cancel] at b
    exact b.congr
      (((source_ae d₀ (mul_nonneg (m 1) (add_nonneg hs.1.le g.le))).sub
        EventuallyEq.rfl).add EventuallyEq.rfl)
  have r₀ := ((((J.add W).add (a.orbit s hs)).sub (a.magnetic s hs)).sub j)
  rw [Mixed.witness_defect d₀ m h g q u _ _ _ _ C]
  unfold Z f
  convert r₀ using 1
  · unfold driftAt
    abel
  ring

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
