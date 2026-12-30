/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumSign
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationCrossover

/-! # Tritium velocity moments and spatial differentiation -/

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
open Velocity LaunchStress

variable {f : Species.Phase → ℝ} {G : Species.Momentum → Space}

theorem moment_regular (a : TestProfile f) (g : Continuous G) :
    ContDiff ℝ 1 (Velocity.moment f G) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (moment_diff a g x).2.differentiableAt,?_⟩
  let K := Prod.snd '' tsupport (Angular.derivative f)
  have k : IsCompact K := a.derivative_compact.isCompact.image continuous_snd
  refine (continuous_parametric_integral_of_continuous (μ:=Species.μ)
    (derivativeRow_cont a g) k).congr ?_
  intro x
  rw [(moment_diff a g x).2.fderiv]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p h
  have m : (x,p) ∉ tsupport (Angular.derivative f) := fun u => h ⟨_,u,rfl⟩
  simp [derivativeRow,image_eq_zero_of_notMem_tsupport m]

def tag (q : ℝ) (e : Space) (p : Species.Momentum) : Space :=
  unitRate 1 p.1 • streamRow q e p

theorem tag_c (q : ℝ) (e : Space) : Continuous (tag q e) :=
  ((continuous_of_discreteTopology : Continuous (unitRate 1)).comp continuous_fst).smul
    (streamRow_cont _ _)

def fluxRow (q : ℝ) (f : Species.Phase → ℝ) (e : Space) :=
  Velocity.moment f (tag q e)

theorem row_regular (a : TestProfile f) (q : ℝ) (e : Space) :
    ContDiff ℝ 1 (fluxRow q f e) ∧ HasCompactSupport (fluxRow q f e) := by
  refine ⟨moment_regular a (tag_c q e),?_⟩
  apply hasCompactSupport_of_vanish (a.compact.isCompact.image continuous_fst)
  intro x h
  have z (p : Species.Momentum) : f (x,p) = 0 :=
    image_eq_zero_of_notMem_tsupport fun j => h ⟨_,j,rfl⟩
  simp only [fluxRow,Velocity.moment,z,zero_smul,integral_zero]

theorem row_div (a : TestProfile f) (q : ℝ) (e z : Space) :
    fieldDiv (fluxRow q f e) z =
      ∫ p : Space, Angular.derivative f (z,1,p) (streamRow q e (1,p),0) := by
  have c : Continuous (fun p => (tag q e p,(0:Space))) :=
    (tag_c _ _).prodMk continuous_const
  rw [fluxRow,moment_div a (tag_c q e),integral_prod _ (partial_integrable a z c),
    integral_count,Finset.sum_eq_single_of_mem (1:Fin 6) (Finset.mem_univ 1)]
  · simp only [tag,unitRate,ite_true,one_smul]
  intro j _ h
  simp [tag,unitRate,h,show ((0:Space),(0:Space)) = 0 from rfl]

end Tritium

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
