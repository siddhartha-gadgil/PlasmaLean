/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialStream

/-! # The diagonal stress is an inverse-rate weighted speed moment -/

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

def diagonal (q : ℝ) (H : Species.Phase → ℝ) (z E p : Space) :=
  ⟪E,H (z,1,p) • weightTag q E (1,p)⟫

theorem diagonal_eq (q : ℝ) (H : Species.Phase → ℝ) (z E p : Space) :
    diagonal q H z E p = H (z,1,p) * delayWeight p * q * ⟪E,Average.V (masses 1) p⟫^2 := by
  simp only [diagonal,weightTag,Tritium.tag,unitRate,ite_true,one_smul,streamRow,mobility,
    real_inner_smul_right,show charges q 1 = q from rfl]
  ring

theorem projection (a : TestProfile H) (q : ℝ) (E z : Space) :
    ⟪stress q H E z,E⟫ = ∫ p, diagonal q H z E p := by
  let f := fun p : Species.Momentum => H (z,p)
  have c : Continuous f := a.continuous.comp (continuous_const.prodMk continuous_id)
  have m : HasCompactSupport f := HasCompactSupport.intro
    (a.compact.isCompact.image continuous_snd) (fun y k =>
      image_eq_zero_of_notMem_tsupport (f:=H) (x:=(z,y)) fun e => k ⟨_,e,rfl⟩)
  have k : Integrable (fun p : Species.Momentum => f p • weightTag q E p) Species.μ :=
    (c.smul (weightTag_cont _ _)).integrable_of_hasCompactSupport m.smul_right
  rw [stress,Velocity.moment,integral_prod _ k,integral_count,
    Finset.sum_eq_single_of_mem (1:Fin 6) (Finset.mem_univ 1)]
  · rw [real_inner_comm,← integral_inner (Measure.ae_count_iff.mp k.prod_right_ae 1)]
    rfl
  intro j _ v
  simp [weightTag,Tritium.tag,unitRate,v]

theorem diagonal_regular (a : TestProfile H) (q : ℝ) (E z : Space) :
    Continuous (diagonal q H z E) ∧ HasCompactSupport (diagonal q H z E) := by
  have c : Continuous (fun p : Space => H (z,1,p) • weightTag q E (1,p)) :=
    (slice_cont a z 1).continuous.smul
    ((weightTag_cont q E).comp ((continuous_const (y:=(1:Fin 6))).prodMk continuous_id))
  refine ⟨continuous_const.inner c,?_⟩
  apply HasCompactSupport.intro (slice_compact a z 1).isCompact
  intro p h
  have e : H (z,1,p) = 0 := image_eq_zero_of_notMem_tsupport (f:=Velocity.slice H z 1) h
  simp [diagonal,e]

end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
