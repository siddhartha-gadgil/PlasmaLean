/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTrialWeight

/-! # Regularity of the annular comparison -/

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

namespace Rates
variable {a : Rates} {Y : ℝ → Species.Phase → ℝ} {r : ℝ}

variable (a)

theorem change_cont (h : Profile X) (p : 0 < r) (s : ℝ) :
    Continuous (Function.uncurry (a.change r s X)) :=
  (a.scaled_cont p s).mul ((Trial.profile_deriv_cont h).add
    (((a.decay_cont p).comp (continuous_snd.comp continuous_snd)).mul h.cont))

theorem support_change (h : Profile X) (r s : ℝ) :
    ∃ D : Set Species.Phase, IsCompact D ∧ ∀ t z, z ∉ D → a.change r s X t z = 0 := by
  obtain ⟨R,_,y⟩ := h.cylinder
  refine ⟨_,cylinder_compact R R,fun t z a => ?_⟩
  have b : (fun u => X u z) = fun _ => 0 := funext fun u => (y u z a).1
  simp [change,(y t z a).1,b]

theorem weight_mem (h : Profile X) (p : 0 < r) (s u : ℝ) :
    MemLp (a.tilted r s X u) 2 Species.ν := by
  obtain ⟨R,_,y⟩ := h.cylinder
  exact (((a.scaled_cont p s).mul h.cont).comp (continuous_const (y:=u) |>.prodMk
    continuous_id)).memLp_of_hasCompactSupport (HasCompactSupport.intro
      (cylinder_compact R R) (fun z a => mul_eq_zero_of_right _ (y u z a).1))

end Rates

end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
