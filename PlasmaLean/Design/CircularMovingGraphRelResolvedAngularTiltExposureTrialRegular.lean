/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTrialTilting

/-! # Regularity of the annular backward attenuation and its time derivative -/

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


variable {X : ℝ → Species.Phase → ℝ}

namespace Trial
variable {r : ℝ}

theorem profile_deriv_cont (h : Profile X) :
    Continuous (fun p : ℝ × Species.Phase => deriv (fun t => X t p.2) p.1) := by
  have c : Continuous (fun p : Fin 6 × (Space × Space) × ℝ =>
      deriv (fun t => X t (p.2.1.1,p.1,p.2.1.2)) p.2.2) := by
    apply continuous_prod_of_discrete_left.mpr
    intro i
    apply (Bath.AngleTest.joint_deriv (n:=1)
      (g:=fun y : Space × Space => fun t => X t (y.1,i,y.2)) ?_).continuous
    exact ((h.smooth i).comp
      (show ContDiff ℝ ∞ (fun z : (Space × Space) × ℝ => (z.2,z.1)) by fun_prop)).of_le
      (by simp)
  exact c.comp (show Continuous (fun p : ℝ × Species.Phase =>
    (p.2.2.1,(p.2.1,p.2.2.2),p.1)) by fun_prop)

theorem change_cont (h : Profile X) (p : 0 < r) (s : ℝ) :
    Continuous (Function.uncurry (change r s X)) :=
  (scaled_cont p s).mul ((profile_deriv_cont h).add
    (((decay_cont p).comp (continuous_snd.comp continuous_snd)).mul h.cont))

theorem support_change (h : Profile X) (r s : ℝ) :
    ∃ D : Set Species.Phase, IsCompact D ∧ ∀ t z, z ∉ D → change r s X t z = 0 := by
  obtain ⟨R,_,y⟩ := h.cylinder
  refine ⟨_,cylinder_compact R R,fun t z a => ?_⟩
  have b : (fun u => X u z) = fun _ => 0 := funext fun u => (y u z a).1
  simp [change,(y t z a).1,b]

theorem profile_mem (h : Profile X) (s : ℝ) : MemLp (X s) 2 Species.ν := by
  obtain ⟨R,_,y⟩ := h.cylinder
  exact (h.cont.comp (continuous_const (y:=s) |>.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro (cylinder_compact R R) (fun z a => (y s z a).1))

theorem weight_mem (h : Profile X) (p : 0 < r) (s u : ℝ) :
    MemLp (tilted r s X u) 2 Species.ν := by
  obtain ⟨R,_,y⟩ := h.cylinder
  exact (((scaled_cont p s).mul h.cont).comp (continuous_const (y:=u) |>.prodMk
    continuous_id)).memLp_of_hasCompactSupport (HasCompactSupport.intro
      (cylinder_compact R R) (fun z a => mul_eq_zero_of_right _ (y u z a).1))

end Trial

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
