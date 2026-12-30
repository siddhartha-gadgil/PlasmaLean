/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialStatic

/-! # The inverse-rate tritium pressure row and its divergence -/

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

def weightTag (q : ℝ) (E : Space) (u : Species.Momentum) :=
  delayWeight u.2 • Tritium.tag q E u

theorem weightTag_cont (q : ℝ) (E : Space) : Continuous (weightTag q E) :=
  (delay_cont.comp continuous_snd).smul (Tritium.tag_c q E)

def stress (q : ℝ) (H : Species.Phase → ℝ) (e : Space) :=
  Velocity.moment H (weightTag q e)

theorem regular (a : TestProfile H) (q : ℝ) (e : Space) :
    ContDiff ℝ 1 (stress q H e) ∧ HasCompactSupport (stress q H e) := by
  refine ⟨Tritium.moment_regular a (weightTag_cont q e),?_⟩
  apply hasCompactSupport_of_vanish (a.compact.isCompact.image continuous_fst)
  intro x h
  have z (p : Species.Momentum) : H (x,p) = 0 :=
    image_eq_zero_of_notMem_tsupport fun j => h ⟨_,j,rfl⟩
  simp only [stress,Velocity.moment,z,zero_smul,integral_zero]

theorem stress_div (a : TestProfile H) (q : ℝ) (e z : Space) :
    fieldDiv (stress q H e) z =
      ∫ p : Space, delayWeight p * Angular.derivative H (z,1,p) (streamRow q e (1,p),0) := by
  have c : Continuous (fun p => (weightTag q e p,(0:Space))) :=
    (weightTag_cont _ _).prodMk continuous_const
  rw [stress,moment_div a (weightTag_cont q e),integral_prod _ (partial_integrable a z c),
    integral_count,Finset.sum_eq_single_of_mem (1:Fin 6) (Finset.mem_univ 1)]
  · apply integral_congr_ae
    filter_upwards with p
    simp only [weightTag,Tritium.tag,unitRate,ite_true,one_smul]
    rw [show (delayWeight p • streamRow q e (1,p),(0:Space)) =
      delayWeight p • (streamRow q e (1,p),(0:Space)) by rw [Prod.smul_mk,smul_zero],
      map_smul,smul_eq_mul]
  intro j _ h
  simp [weightTag,Tritium.tag,unitRate,h,show ((0:Space),(0:Space)) = 0 from rfl]

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
