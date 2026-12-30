/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureCollision
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureDiscrete

/-! # Local Lorentz control for drift of both comparison pieces -/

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

def electricField (d : BalancedPulse b W S w Λ L F hi rate) (n : ℕ) :=
  Species.E (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) (d.evolution.run n).u

def magneticField (d : BalancedPulse b W S w Λ L F hi rate) (n : ℕ) :=
  let a := d.evolution.run n
  Species.B (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) a.D a.u

def driftAt (d : BalancedPulse b W S w Λ L F hi rate) (n : ℕ) (s : ℝ) :=
  advect (chargeUnit ε) ((electricField d n).val s) ((magneticField d n).val s)

theorem moving_near (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ y ≥ (0:ℝ),
      ∀ d : BalancedPulse b W S w Λ L F hi (clock y), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (0:ℝ) τ, ∀ t > (0:ℝ),
        Angular.Bound (driftAt d n s (moving d₀ y t) -
          transport d₀ (moving d₀ y t)) η := by
  obtain ⟨A,_,a⟩ := angular_cylinder d₀.profile.data
  obtain ⟨B,_,l⟩ := derivative_uniform d₀.profile.data
  obtain ⟨δ,q,k⟩ := advect_near (chargeUnit ε) A b.Rₘ B (magnetic_cont d₀) p
  obtain ⟨τ,v,f⟩ := uniform_local_force d₀ (A+1) q
  refine ⟨τ,v,?_⟩
  intro y py d
  filter_upwards [f d] with n g
  intro s hs t ht
  exact k _ _ (((electricField d n).diff s).continuous)
    (((magneticField d n).diff s).continuous) (g s hs) (moving d₀ y t)
    (angular_test d₀.profile.data (primary_pos py) ht)
    (fun z e => (a (clock y) t z e).2) (l _ (primary_pos py) t ht.le)

include d₀ in
theorem trial_near (h : Profile X) (T : ℝ) (p : 0 < η) :
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ᶠ y : ℝ in atTop,
      ∀ d : BalancedPulse b W S w Λ L F hi (clock y), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (0:ℝ) τ, ∀ u ∈ Icc (0:ℝ) T,
        Angular.Bound (y⁻¹ • X u) η ∧
        Angular.Bound (y⁻¹ • driftAt d n s (X u)) η := by
  obtain ⟨A,δ,q,C,_,j⟩ := h.drift (chargeUnit ε) (magnetic_cont d₀) T
  obtain ⟨τ,v,f⟩ := uniform_local_force d₀ A q
  refine ⟨τ,v,?_⟩
  filter_upwards [eventually_ge_atTop (C/η),eventually_gt_atTop 0] with y m py
  intro d
  filter_upwards [f d] with n g
  intro s hs u hu
  obtain ⟨a,b⟩ := j u hu _ _ (((electricField d n).diff s).continuous)
    (((magneticField d n).diff s).continuous) (g s hs)
  have r : |y⁻¹| * C ≤ η := by
    rw [abs_of_pos (inv_pos.mpr py),inv_mul_le_iff₀ py]
    exact (div_le_iff₀ p).mp m
  exact ⟨(a.smul _).mono r,(b.smul _).mono r⟩


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
