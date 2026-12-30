/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRead

/-! # Pointwise multipliers with a measurable envelope -/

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


variable {m : Species.Momentum → ℝ} {B : ℝ}

structure Mask (m : Species.Momentum → ℝ) (B : ℝ) : Prop where
  meas : Measurable m
  bd : ∀ y, |m y| ≤ B

theorem Mask.mem (h : Mask m B) (X : PhaseHilbert) :
    MemLp (fun z : Species.Phase => m z.2 * X z) 2 Species.ν := by
  refine (Lp.memLp X).of_le_mul (c:=B)
    ((h.meas.comp measurable_snd).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards with z
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.bd _) (norm_nonneg _)

def Mask.linear (h : Mask m B) : PhaseHilbert →ₗ[ℝ] PhaseHilbert where
  toFun X := pack (fun z => m z.2 * X z)
  map_add' X Y := by
    refine Lp.ext ((pack_ae (h.mem _)).trans (EventuallyEq.trans ?_
      (Lp.coeFn_add ..).symm))
    filter_upwards [pack_ae (h.mem X),pack_ae (h.mem Y),Lp.coeFn_add X Y] with z a b c
    rw [Pi.add_apply,a,b,c,Pi.add_apply,mul_add]
  map_smul' a X := by
    refine Lp.ext ((pack_ae (h.mem _)).trans (EventuallyEq.trans ?_
      (Lp.coeFn_smul ..).symm))
    filter_upwards [pack_ae (h.mem X),Lp.coeFn_smul a X] with z b c
    rw [Pi.smul_apply,b,c,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
    rfl

def Mask.transform (h : Mask m B) : PhaseHilbert →L[ℝ] PhaseHilbert :=
  h.linear.mkContinuous B (fun X => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [pack_ae (h.mem X)] with z y
    change ‖pack (fun z => m z.2 * X z) z‖ ≤ _
    rw [y,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h.bd _) (norm_nonneg _))

theorem Mask.ae (h : Mask m B) (X : PhaseHilbert) :
    ⇑(h.transform X) =ᵐ[Species.ν] fun z => m z.2 * X z := pack_ae (h.mem X)

theorem Mask.read (h : Mask m B) (q L : ℝ) (X : PhaseHilbert) :
    current q L (h.transform X) = Exposure.read q L m X :=
  current_pack q L (h.mem X)

theorem Mask.bound (h : Mask m B) (X : PhaseHilbert) :
    ‖h.transform X‖ ≤ B*‖X‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [h.ae X] with z e
  rw [e,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h.bd _) (norm_nonneg _)


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
