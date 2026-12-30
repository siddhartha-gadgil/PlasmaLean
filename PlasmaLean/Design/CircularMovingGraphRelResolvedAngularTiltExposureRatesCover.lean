/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesBlend
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesDense

/-! # Uniform approximation of a time-dependent source at every limiting rate -/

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

variable {Y : ℝ → PhaseHilbert} {K : Set ℝ} {r : ℝ}

theorem finite_glue (q : 0 < r)
    (h : ∀ t ∈ K, ∃ X, a.Flexible X ∧
      ∀ u ∈ K, dist u t < r → Angular.Bound (⇑(Y u) - X u) η)
    (D : Finset ℝ) (d : ∀ t ∈ D, t ∈ K) :
    ∃ X, a.Flexible X ∧ ∀ u ∈ K, (∃ t ∈ D, dist u t < r/2) →
      Angular.Bound (⇑(Y u) - X u) η := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0,a.flexible_zero,by simp⟩
  | @insert t D _ ih =>
    obtain ⟨X,y,b⟩ := h t (d t (Finset.mem_insert_self ..))
    obtain ⟨Z,f,g⟩ := ih (fun s l => d s (Finset.mem_insert_of_mem l))
    let ψ : ContDiffBump t := ⟨r/2,r,half_pos q,half_lt_self q⟩
    refine ⟨blend ψ X Z,y.blend f ψ.contDiff,?_⟩
    intro u k e
    by_cases j : dist u t < r/2
    · have w := ψ.one_of_mem_closedBall (x:=u) j.le
      simpa only [blend,w,one_smul,sub_self,zero_smul,add_zero] using
        b u k (j.trans (half_lt_self q))
    have p : ∃ v ∈ D, dist u v < r/2 := by
      obtain ⟨v,i,c⟩ := e
      rcases Finset.mem_insert.mp i with l|l
      · exact False.elim (j (l ▸ c))
      exact ⟨v,l,c⟩
    by_cases i : dist u t < r
    · exact blend_bound ψ.nonneg ψ.le_one (b u k i) (g u k p)
    have w := ψ.zero_of_le_dist (x:=u) (le_of_not_gt i)
    simpa only [blend,w,zero_smul,sub_zero,one_smul,zero_add] using g u k p

theorem uniform (k : IsCompact K) (c : ContinuousOn Y K)
    (p : 0 < η) :
    ∃ X Z, a.Pair X Z ∧ Profile (a.rhs X Z) ∧
      ∀ s ∈ K, Angular.Bound (⇑(Y s) - a.rhs X Z s) η := by
  obtain ⟨r,q,u⟩ := Metric.uniformContinuousOn_iff.mp
    (k.uniformContinuousOn_of_continuous c) _ (half_pos p)
  have b (t : ℝ) (m : t ∈ K) :
      ∃ X, a.Flexible X ∧ ∀ z ∈ K, dist z t < r → Angular.Bound (⇑(Y z) - X z) η := by
    obtain ⟨X,h,b⟩ := packet_dense (Lp.memLp (Y t)) (half_pos p)
    refine ⟨fun _ => X,a.packet_flexible h,fun z e v => ?_⟩
    have j := (difference_bound (u z e t m v).le).add b
    rwa [sub_add_sub_cancel,add_halves] at j
  obtain ⟨D,d,m⟩ := k.elim_nhds_subcover (fun t => ball t (r/2))
    (fun _ _ => ball_mem_nhds _ (half_pos q))
  obtain ⟨G,h,f⟩ := a.finite_glue q b D d
  obtain ⟨j,X,Z,l,e⟩ := h.attain
  refine ⟨X,Z,l,e.symm ▸ j,?_⟩
  intro s hs
  rw [e]
  obtain ⟨t,g,w⟩ := mem_iUnion₂.mp (m hs)
  exact f s hs ⟨t,g,mem_ball.mp w⟩

end Rates


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
