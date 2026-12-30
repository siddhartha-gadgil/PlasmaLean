/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureGradient
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureStrong

/-! # Perturbing the magnetic drift along a fixed compact trial family -/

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


variable {X Y : ℝ → Species.Phase → ℝ} {y T η : ℝ}

variable {I : Space → Space}

theorem Profile.static_cont (h : Profile X) (q : ℝ) (i : Continuous I) :
    Continuous (fun s => pack (advect q 0 I (X s))) := by
  obtain ⟨R,_,y⟩ := h.cylinder
  refine pack_joint (X:=fun s => advect q 0 I (X s))
    (h.grad.clm_apply ((drift_continuous q continuous_zero i).comp continuous_snd))
    (cylinder_compact R R) ?_
  intro s z e
  rw [advect,(y s z e).2]
  rfl

theorem Profile.drift (h : Profile X) (q : ℝ) (i : Continuous I) (T : ℝ) :
    ∃ A : ℝ, ∃ δ > (0:ℝ), ∃ C > (0:ℝ),
    ∀ s ∈ Icc (0:ℝ) T, ∀ D H : Space → Space, Continuous D → Continuous H →
    fieldError D H I A ≤ δ →
      Angular.Bound (X s) C ∧ Angular.Bound (advect q D H (X s)) C := by
  obtain ⟨R,_,j⟩ := h.cylinder
  obtain ⟨B,u⟩ := (isCompact_Icc.prod (cylinder_compact R R)).exists_bound_of_continuousOn
    (s:=Icc (0:ℝ) T ×ˢ Angular.cylinder R R) h.grad.continuousOn
  obtain ⟨δ,p,c⟩ := advect_near q R R |B| i zero_lt_one
  obtain ⟨C,m⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn
    h.strong.continuousOn
  obtain ⟨K,l⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn
    (h.static_cont q i).continuousOn
  refine ⟨R+1,δ,p,1+|K|+|C|,by positivity,?_⟩
  intro s hs D H d a w
  have v := c D H d a w (X s) (h.test s) (fun z e => (j s z e).2) (fun z => by
    by_cases e : z ∈ Angular.cylinder R R
    · exact (u (s,z) ⟨hs,e⟩).trans (le_abs_self _)
    rw [(j s z e).2,norm_zero]
    exact abs_nonneg _)
  have g : Angular.Bound (advect q 0 I (X s)) |K| :=
    ⟨(h.test s).advect_mem q continuous_zero i,by rw [← size_pack
      ((h.test s).advect_mem q continuous_zero i)]; exact (l s hs).trans (le_abs_self _)⟩
  have k := v.add g
  rw [sub_add_cancel] at k
  refine ⟨⟨(h.test s).mem,?_⟩,k.mono (le_add_of_nonneg_right (abs_nonneg _))⟩
  rw [← size_pack (h.test s).mem]
  exact ((m s hs).trans (le_abs_self _)).trans (le_add_of_nonneg_left (by positivity))


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
