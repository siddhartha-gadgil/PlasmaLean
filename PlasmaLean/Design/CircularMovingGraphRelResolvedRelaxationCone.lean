/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationFinite

/-! # The closed cone of fields locally parallel to the launch current -/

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


variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {i : Fin 6}

namespace Relaxation

def Along (V A : MaxwellGroup.State) : Prop :=
  ∀ᵐ z, ∃ a : ℝ, 0 ≤ a ∧ A z = a • V z

def Forward (V A : MaxwellGroup.State) : Prop :=
  ∀ᵐ z, ∃ a : ℝ, 0 < a ∧ A z = a • V z

theorem Forward.along (h : Forward V A) : Along V A :=
  h.mono fun _ ⟨a,p,e⟩ => ⟨a,p.le,e⟩

theorem along_zero (V : MaxwellGroup.State) : Along V 0 := by
  filter_upwards [Lp.coeFn_zero Fiber 2 (volume : Measure Space)] with z h
  exact ⟨0,le_rfl,by rw [h,Pi.zero_apply,zero_smul]⟩

theorem Along.add (a : Along V A) (b : Along V B) : Along V (A+B) := by
  filter_upwards [a,b,Lp.coeFn_add A B] with z h j e
  obtain ⟨s,p,u⟩ := h
  obtain ⟨t,q,v⟩ := j
  exact ⟨s+t,add_nonneg p q,by rw [e,Pi.add_apply,u,v,add_smul]⟩

theorem Along.smul (a : Along V A) (p : 0 ≤ s) : Along V (s • A) := by
  filter_upwards [a,Lp.coeFn_smul s A] with z h e
  obtain ⟨t,q,u⟩ := h
  exact ⟨s*t,mul_nonneg p q,by rw [e,Pi.smul_apply,u,smul_smul]⟩

theorem Along.formula (a : Along V A) :
    ∀ᵐ z, A z = (‖A z‖ / ‖V z‖) • V z := by
  filter_upwards [a] with z h
  obtain ⟨s,p,u⟩ := h
  by_cases j : V z = 0
  · simp [u,j]
  rw [u,norm_smul,Real.norm_of_nonneg p,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr j)]

theorem along_closed (V : MaxwellGroup.State) : IsClosed {A | Along V A} := by
  apply IsSeqClosed.isClosed
  intro f A h u
  obtain ⟨n,_,y⟩ := (tendstoInMeasure_of_tendsto_Lp u).exists_seq_tendsto_ae
  have a := ae_all_iff.mpr fun i => Along.formula (h (n i))
  change Along V A
  filter_upwards [a,y] with z b k
  refine ⟨‖A z‖ / ‖V z‖,by positivity,?_⟩
  exact tendsto_nhds_unique k
    (((k.norm.div_const ‖V z‖).smul_const (V z)).congr'
      (Eventually.of_forall fun i => (b i).symm))

theorem along_convex (V : MaxwellGroup.State) : Convex ℝ {A | Along V A} := by
  intro A a B b s t p q _
  exact (Along.smul a p).add (Along.smul b q)

theorem along_average (i : IntervalIntegrable I volume 0 1)
    (h : ∀ x ∈ Ioc (0:ℝ) 1, Along V (I x)) :
    Along V (∫ x in (0:ℝ)..1, I x) := by
  let m := volume.restrict (Ioc (0:ℝ) 1)
  have : IsProbabilityMeasure m := ⟨by simp [m,Real.volume_Ioc]⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (along_convex V).integral_mem (along_closed V)
    ((ae_restrict_mem measurableSet_Ioc).mono h) i.1

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
