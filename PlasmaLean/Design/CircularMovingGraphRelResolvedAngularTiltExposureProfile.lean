/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrial
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltLapProduct

/-! # Algebra of smooth spatially localized profiles -/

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


open Bath.AngleTest
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
open Rel.Mild.Pulse.Retarded.Tilt
variable {X Y : ℝ → Species.Phase → ℝ}

theorem Profile.time (h : Profile X) (z : Species.Phase) :
    ContDiff ℝ ∞ (fun t => X t z) :=
  (h.smooth z.2.1).comp (show ContDiff ℝ ∞ (fun t : ℝ => (t,z.1,z.2.2)) by fun_prop)

theorem Profile.fiber (h : Profile X) (t : ℝ) (x : Space) (i : Fin 6) :
    ContDiff ℝ 2 (fun p => X t (x,i,p)) :=
  ((h.smooth i).comp (show ContDiff ℝ ∞ (fun p : Space => (t,x,p)) by fun_prop)).of_le
    (by simp)

theorem Profile.add (h : Profile X) (k : Profile Y) : Profile (X + Y) := by
  refine ⟨fun i => (h.smooth i).add (k.smooth i),?_⟩
  obtain ⟨A,a,r,u,h⟩ := h.support
  obtain ⟨B,b,s,v,k⟩ := k.support
  refine ⟨max A B,lt_max_of_lt_left a,min r s,lt_min u v,?_⟩
  intro t z n
  by_cases l : X t z = 0
  · have j := k t z (by simpa [l] using n)
    exact ⟨j.1.trans (le_max_right ..),(min_le_right ..).trans j.2.1,
      j.2.2.trans (le_max_right ..)⟩
  have j := h t z l
  exact ⟨j.1.trans (le_max_left ..),(min_le_left ..).trans j.2.1,
    j.2.2.trans (le_max_left ..)⟩

theorem Profile.mul (h : Profile X)
    (k : ∀ i : Fin 6, ContDiff ℝ ∞ (fun z : ℝ × Space × Space =>
      Y z.1 (z.2.1, i, z.2.2))) : Profile (X * Y) := by
  obtain ⟨A,a,r,u,o⟩ := h.support
  exact ⟨fun i => (h.smooth i).mul (k i),A,a,r,u,fun t z n =>
    o t z (left_ne_zero_of_mul n)⟩

theorem profile_zero : Profile (0 : ℝ → Species.Phase → ℝ) :=
  ⟨fun _ => contDiff_const,1,zero_lt_one,1,zero_lt_one,fun _ _ h => False.elim (h rfl)⟩

theorem Trial.add (h : Trial X) (k : Trial Y) : Trial (X + Y) :=
  ⟨h.toProfile.add k.toProfile,by simp [h.init,k.init]⟩

def Reachable (Y : ℝ → Species.Phase → ℝ) : Prop :=
  Profile Y ∧ ∃ X, Trial X ∧ forced X = Y

theorem reachable_zero : Reachable (0 : ℝ → Species.Phase → ℝ) := by
  refine ⟨profile_zero,0,⟨profile_zero,fun _ => rfl⟩,?_⟩
  funext s z
  simp [forced,Exposure.lap,Bath.AngleTest.lap,curve,Function.comp_def]


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
