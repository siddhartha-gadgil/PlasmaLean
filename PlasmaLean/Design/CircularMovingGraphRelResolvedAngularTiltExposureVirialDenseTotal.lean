/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseUniform
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseExtend
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialDenseNorm

/-! # Strong density of reachable time-modulated packets in the phase Hilbert space -/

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


open Velocity LaunchStress
open Rel.Transfer Rel.Kernel.Local.Reaction
open Bath (Turn)
variable {i : Fin 6} {p : Space} {f : Space → ℝ} {H : Species.Phase → ℝ}

namespace PolynomialPackets


theorem annular (a : Angular.Annular H) {η : ℝ} (p : 0 < η) :
    ∃ X, Flexible (fun _ => X) ∧ Angular.Bound (H-X) η := by
  obtain ⟨G,h,j⟩ := cut_exists a
  have m := test h.toProfile
  let K := tsupport G
  have : CompactSpace K := isCompact_iff_compactSpace.mp m.compact
  have o : ∀ z, z ∉ K → G z = 0 := fun _ e => image_eq_zero_of_notMem_tsupport e
  obtain ⟨r,u,w⟩ := error_scale m.mem p
  obtain ⟨g,t,l⟩ := uniform K a.test.continuous u
  obtain ⟨X,k,v,z⟩ := extend h o g t
  refine ⟨X,k,w _ (a.test.mem.sub (test k.reachable.1).mem) ?_⟩
  intro x
  have eq : H x = G x * H x := by
    by_cases n : H x = 0
    · rw [n,mul_zero]
    rw [j x n,one_mul]
  rw [Pi.sub_apply]
  by_cases f : x ∈ K
  · rw [v ⟨x,f⟩,eq,← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (l ⟨x,f⟩) (norm_nonneg _)
  rw [z x f,eq,o x f,zero_mul,sub_zero,norm_zero,zero_mul]

end PolynomialPackets

/-- Any phase datum is approximable by a single packet sum which stays
reachable after multiplication by any smooth function of time. -/
theorem dense {Y : Species.Phase → ℝ} (h : MemLp Y 2 Species.ν) {η : ℝ} (p : 0 < η) :
    ∃ X, Flexible (fun _ => X) ∧ Angular.Bound (Y-X) η := by
  obtain ⟨G,u,v⟩ := Angular.dense_annulus h (half_pos p)
  obtain ⟨X,a,b⟩ := PolynomialPackets.annular u (half_pos p)
  exact ⟨X,a,by simpa only [sub_add_sub_cancel,add_halves] using v.add b⟩

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
