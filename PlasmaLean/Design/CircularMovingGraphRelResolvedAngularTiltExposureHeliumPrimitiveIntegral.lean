/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumPrimitiveDerivative

/-! # Hilbert-valued integrals without differentiability at zero -/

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

namespace Helium

variable {q F G H : ℝ} {r f g h : Species.Momentum → ℝ}
  {X : PhaseHilbert} {S : PhaseHilbert →L[ℝ] MaxwellGroup.State}
  {A : ℝ → PhaseHilbert →L[ℝ] MaxwellGroup.State}

theorem packet_integral (p : 0 ≤ s) (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (v : Mask g G) (i : ∀ y, f y * r y = g y) (X : PhaseHilbert) :
    ∫ t in Ioc (0:ℝ) s, packet r g X t = packet r f X 0 - packet r f X s := by
  have k (t : ℝ) (h : t ∈ Ioo (0:ℝ) s) :
      HasDerivAt (-packet r f X) (packet r g X t) t := by
    have u₀ := (packet_deriv m n u v i X h.1).neg
    rw [neg_neg] at u₀
    exact u₀
  have j : IntervalIntegrable (packet r g X) volume 0 s :=
    ((packet_cont m n v X).mono (by rw [uIcc_of_le p]; exact Icc_subset_Ici_self)).intervalIntegrable
  rw [← intervalIntegral.integral_of_le p,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p
      (((packet_cont m n u X).mono Icc_subset_Ici_self).neg) k j]
  rw [Pi.neg_apply,Pi.neg_apply]
  abel

theorem read_integral (p : 0 ≤ s) (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (v : Mask g G) (i : ∀ y, f y * r y = g y) (X : PhaseHilbert) :
    ∫ t in Ioc (0:ℝ) s, read q L (amplitude r g t) X =
      read q L f X - read q L (amplitude r f s) X := by
  have z : amplitude r f 0 = f := by ext y; simp [amplitude]
  have k : IntegrableOn (packet r g X) (Ioc (0:ℝ) s) :=
    ((packet_cont m n v X).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  trans ∫ t in Ioc (0:ℝ) s, current q L (packet r g X t)
  · apply setIntegral_congr_fun measurableSet_Ioc
    exact fun _ h => (packet_read m n v X h.1.le).symm
  rw [(current q L).integral_comp_comm k,packet_integral p m n u v i X,map_sub,
    packet_read m n u X le_rfl,packet_read m n u X p,z]

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
