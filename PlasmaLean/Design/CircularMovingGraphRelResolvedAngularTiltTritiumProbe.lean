/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumWeak

/-! # Uniform scalar moment and reaction estimates for matched measurements -/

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


namespace Tritium
open Relaxation Conduction.Transit.Heat Sample Transport Rel.Average
open Rel.Transfer Rel.Kernel.Local.Reaction
variable {a h g : Space → ℝ} {i : Fin 6}

theorem probes (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a) :
    ∃ A ≥ (0:ℝ), Probe a A := by
  obtain ⟨B,k⟩ := ka.exists_bound_of_continuous ca.continuous
  obtain ⟨C,g⟩ := (ka.fderiv ℝ).exists_bound_of_continuous (ca.continuous_fderiv (by simp))
  exact ⟨max B C,(norm_nonneg _).trans ((k 0).trans (le_max_left _ _)),ca,
    fun p => (k p).trans (le_max_left _ _),fun p => (g p).trans (le_max_right _ _)⟩

theorem twice_probes (c : ContDiff ℝ 2 h) (k : HasCompactSupport h) :
    ∃ D ≥ (0:ℝ), (∀ p, ‖h p‖ ≤ D) ∧ (∀ p, ‖fderiv ℝ h p‖ ≤ D) := by
  obtain ⟨A,i⟩ := k.exists_bound_of_continuous c.continuous
  obtain ⟨B,j⟩ := (k.fderiv ℝ).exists_bound_of_continuous (c.continuous_fderiv (by norm_num))
  exact ⟨max A B,(norm_nonneg _).trans ((i 0).trans (le_max_left _ _)),
    fun p => (i p).trans (le_max_left _ _),fun p => (j p).trans (le_max_right _ _)⟩

theorem radius (kh : HasCompactSupport h) :
    ∃ R : ℝ, tsupport h ⊆ closedBall 0 R ∧ (∀ p, R < ‖p‖ → h p = 0) := by
  obtain ⟨R,k⟩ := (show IsCompact (tsupport h) from kh).isBounded.subset_closedBall 0
  exact ⟨R,k,fun p hp => image_eq_zero_of_notMem_tsupport
    (fun m => hp.not_ge (mem_closedBall_zero_iff.mp (k m)))⟩

theorem moment_bound (b : Family J x (chargeUnit ε) M 10)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) :
    ∃ B ≥ (0:ℝ), ∀ {rate} {d : BalancedPulse b W S w Λ L F hi rate},
    ∀ (r : Measurement d) (t : ℝ) (i : Fin 6), ‖Relaxation.moment i a h r.cells t‖ ≤ B := by
  obtain ⟨R,_,u⟩ := radius kh
  obtain ⟨A,p,q⟩ := probes ca ka
  obtain ⟨D,_,l,_⟩ := twice_probes ch kh
  let B := A * (volume.real (closedBall (0:Space) R) * ((b.P.A+10*b.N)*D))
  refine ⟨volume.real (tsupport a)*|B|,by positivity,?_⟩
  intro rate d r t i
  refine Relaxation.support_bound ka ?_ ?_
  · intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  intro z
  exact (Relaxation.product_bound (r.traces.box t) q p i (fun p => l p) u z).trans
    (le_abs_self B)

theorem initial_cap (d₀ : BalancedPulse b W S w Λ L F hi rate) (r₀ : Measurement d₀) :
    ∃ B ≥ (0:ℝ), ∀ {rate} {d : BalancedPulse b W S w Λ L F hi rate},
    ∀ (r : Measurement d) (t : ℝ) (z : Space),
      ∀ᵐ p ∂Species.μ, ‖rawLaw v.a.p b.P (r.cells t z) p‖ ≤ B := by
  obtain ⟨_,q⟩ := (r₀.traces.box 0 0).exists
  obtain ⟨B,p,j⟩ := Relaxation.source_cap b.P _ v.a.p (q.1.trans q.2)
  refine ⟨B,p,?_⟩
  intro rate d r t z
  exact j L _ ⟨q.1.trans q.2,r.traces.box t z,r.traces.fuel t z,r.traces.support t z⟩

theorem source_bound (d₀ : BalancedPulse b W S w Λ L F hi rate) (r₀ : Measurement d₀)
    (ca : ContDiff ℝ ∞ a) (ka : HasCompactSupport a)
    (ch : ContDiff ℝ 2 h) (kh : HasCompactSupport h) :
    ∃ B ≥ (0:ℝ), ∀ {rate} {d : BalancedPulse b W S w Λ L F hi rate},
    ∀ (r : Measurement d) (i : Fin 6), ∀ t ∈ Icc (0:ℝ) 10,
      ‖reactions v.a.p b.P r.cells (trial i a h) t‖ ≤ B := by
  obtain ⟨R,_,u⟩ := radius kh
  obtain ⟨A,p,q⟩ := probes ca ka
  obtain ⟨D,b₁,l,_⟩ := twice_probes ch kh
  obtain ⟨B,j,k⟩ := initial_cap d₀ r₀
  refine ⟨volume.real (tsupport a) * (A * (volume.real (closedBall (0:Space) R) *
    (B*D))),by positivity,?_⟩
  intro rate d r i t ht
  unfold reactions
  refine Relaxation.support_bound ka ?_ ?_
  · intro z hz
    rw [cell_test ht,image_eq_zero_of_notMem_tsupport hz,zero_mul]
  intro z
  rw [cell_test ht,norm_mul]
  refine mul_le_mul (q.value z) (Relaxation.bound_integral ?_ ?_) (norm_nonneg _) p
  · filter_upwards [species_ae (k r t z) i] with p hp
    rw [norm_mul]
    exact mul_le_mul hp (l _) (norm_nonneg _) j
  intro p hp
  rw [u p hp,mul_zero]

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
