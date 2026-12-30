/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureObserve
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesScale

/-! # Restoring the linear tritium response in a polynomial trial -/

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


namespace Observe

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)
  {a : Rates} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
  {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

open Discrepancy.Comparison

variable {G : Species.Phase → ℝ}

def replace (X : ℝ → Species.Phase → ℝ) (G : Species.Phase → ℝ)
    (s : ℝ) (z : Species.Phase) := if z.2.1 = 1 then s * G z else X s z

theorem replace_profile (h : Profile X) (g : Profile (fun _ => G)) :
    Profile (replace X G) := by
  obtain ⟨A,p,u,j,f⟩ := h.support
  obtain ⟨B,q,v,k,m⟩ := g.support
  refine ⟨fun i => ?_,max A B,lt_max_of_lt_left p,min u v,lt_min j k,fun t z b => ?_⟩
  · by_cases e : i = 1
    · simpa only [replace,e,ite_eq_left] using
        (show ContDiff ℝ ∞ (fun z : ℝ × Space × Space => z.1 * G (z.2.1,1,z.2.2)) from
          contDiff_fst.mul (g.smooth 1))
    simpa only [replace,ite_eq_right e] using h.smooth i
  unfold replace at b
  split at b
  · have w := m t z (right_ne_zero_of_mul b)
    exact ⟨w.1.trans (le_max_right ..),(min_le_right ..).trans w.2.1,
      w.2.2.trans (le_max_right ..)⟩
  have w := f t z b
  exact ⟨w.1.trans (le_max_left ..),(min_le_left ..).trans w.2.1,
    w.2.2.trans (le_max_left ..)⟩

theorem replace_pair (h : a.Pair X Y) (g : Profile (fun _ => G)) :
    a.Pair (replace X G) Y := by
  refine ⟨⟨replace_profile h.lead.toProfile g,fun z => ?_⟩,h.aux,?_,h.off⟩
  · simp [replace,h.lead.init]
  intro i b s x p p' e
  have v : i ≠ 1 := fun j => a.keep _ (by decide : (1:Fin 6) < 3) (j ▸ b)
  simp only [replace,ite_eq_right v,h.radial i b s x p p' e]

end Observe


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
