/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumNet

/-! # Every fixed linear observable sees weakly small propagation delay -/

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

variable {β' : Fin 6 → ℝ} {dd : BalancedPulse b W S w Λ L F hi (fun i z => β' i/z^3)}
  {r : Measurement dc} {r' : Measurement dd} {U : Set Space} {H : Species.Phase → ℝ}

variable {G G' : Space → Space → ℝ} {C R : ℝ}

variable {σ : ℝ}

variable {θ : ℝ → Fin 6 → ℝ}
    {device : ∀ t : ℝ, BalancedPulse b W S w Λ L F hi (fun i z => θ t i/z^3)}

theorem shift_weak (ψ : MaxwellGroup.State →L[ℝ] ℝ) {η : ℝ} (p : 0 < η) :
    ∃ δ > (0:ℝ), ∀ t ∈ Icc (0:ℝ) δ, ∀ Z : MaxwellGroup.State,
      ‖ψ (free t Z) - ψ Z‖ ≤ η * ‖Z‖ := by
  let Y := (InnerProductSpace.toDual ℝ MaxwellGroup.State).symm ψ
  have q := Metric.continuousAt_iff.mp ((free_cont Y).continuousAt (x:=0)) η p
  obtain ⟨δ,d,h⟩ := q
  refine ⟨δ/2,half_pos d,?_⟩
  intro t ht Z
  have b := h (x:=t) (by rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; linarith [ht.2])
  rw [dist_eq_norm,free_zero,norm_sub_rev] at b
  have l (X : MaxwellGroup.State) : ψ X = ⟪Y,X⟫ := InnerProductSpace.toDual_symm_apply.symm
  have j : ⟪free t Y,free t Z⟫ = ⟪Y,Z⟫ := by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add,(free t).norm_map,(free t).norm_map,(free t).norm_map]
  rw [l,l,← j,← inner_sub_left]
  exact (norm_inner_le_norm ..).trans (mul_le_mul b.le ((free t).norm_map Z).le
    (norm_nonneg _) p.le)

theorem FastPath.gap (f : FastPath α θ)
    (r : Measurement dc) (lim : ∀ t, Measurement (device t)) :
    ∃ σ ∈ Ioc (0:ℝ) 1, ∃ K > (0:ℝ), ∀ t,
    ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) σ),
      ‖dc.evolution.J s - (device t).evolution.J s‖ ≤ K*s := by
  obtain ⟨σ,j,K,k,h⟩ := current_uniform dc
  refine ⟨σ,j,K+K,by positivity,?_⟩
  intro t
  filter_upwards [ae_restrict_mem measurableSet_Ioc,h α f.pos dc r,
    h _ (f.nonneg t) _ (lim t)] with s hs a₁ a₂
  have q : pulseSlope dc.profile.data (θ t) s = pulseSlope dc.profile.data α s := by
    rw [pulseSlope,pulseSlope,← f.same t 0 (by decide),← f.same t 2 (by decide)]
  rw [q] at a₂
  have l := (norm_sub_le ..).trans (add_le_add a₁ a₂)
  have e : current₀ (device t) = current₀ dc := rfl
  rw [sub_sub_sub_cancel_right,e,← smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hs.1).le,inv_mul_le_iff₀ hs.1,mul_comm s] at l
  exact l

theorem reader_project (ha : MemLp a 2 volume) (E : Space) (A : MaxwellGroup.State) :
    reader a E (project A) = reader a E A := by
  rw [reader_apply ha,reader_apply ha]
  apply integral_congr_ae
  filter_upwards [select.coeFn_compLpL A] with z h
  rw [project,h]
  change a z * ⟪E,readE (electricMap (readE (A z)))⟫ = _
  rw [read_source]
  rfl

end Tritium
end Onset


end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
