/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesScale

/-! # Uniform bounds on a compact trial and its time derivative -/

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


namespace Rates
variable (a : Rates)
  {X Y : ℝ → Species.Phase → ℝ} {y T η γ R : ℝ} {Q : ℝ → ℝ}

def timeDer (X : ℝ → Species.Phase → ℝ) (s : ℝ) (z : Species.Phase) :=
  deriv (fun t => X t z) s

theorem time_profile (h : Profile X) : Profile (timeDer X) := by
  obtain ⟨A,p,r,q,w⟩ := h.support
  refine ⟨fun i => ?_,A,p,r,q,fun s z l => ?_⟩
  · let F (e : ℝ × Space × Space) (t : ℝ) := X t (e.2.1,i,e.2.2)
    have c : ContDiff ℝ ∞ (Function.uncurry F) :=
      (h.smooth i).comp (show ContDiff ℝ ∞ (fun z : (ℝ × Space × Space) × ℝ =>
        (z.2,z.1.2)) by fun_prop)
    exact (c.fderiv (contDiff_fst (E:=ℝ) (F:=Space × Space))
      (by simp : ((∞:ℕ∞ω)+1) ≤ (∞:ℕ∞ω))).clm_apply (contDiff_const (c:=(1:ℝ)))
  by_contra e
  have u : ∀ t, X t z = 0 := fun t => by_contra (fun n => e (w t z n))
  exact l (by simp [timeDer,u])

theorem bounded (h : Profile X) (T : ℝ) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (0:ℝ) T, Angular.Bound (X s) C := by
  obtain ⟨A,u⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn
    h.strong.continuousOn
  refine ⟨|A|+1,by positivity,fun s w => ⟨(h.test s).mem,?_⟩⟩
  rw [← size_pack (h.test _).mem]
  exact (u s w).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
