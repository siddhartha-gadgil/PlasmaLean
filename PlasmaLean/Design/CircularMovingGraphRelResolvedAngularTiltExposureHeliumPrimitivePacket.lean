/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureHeliumPrimitiveDominated

/-! # Bounded exponential masks for possibly unbounded damping -/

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

def amplitude (r f : Species.Momentum → ℝ) (t : ℝ) (y : Species.Momentum) :=
  f y * Real.exp (-(r y)*t)

def packet (r f : Species.Momentum → ℝ) (X : PhaseHilbert) (t : ℝ) : PhaseHilbert :=
  pack fun z => amplitude r f t z.2 * X z

theorem amplitude_mask (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (p : 0 ≤ t) : Mask (amplitude r f t) F := by
  refine ⟨u.meas.mul ((m.neg.mul measurable_const).exp),?_⟩
  intro y
  rw [amplitude,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (n _)) p))).trans
      (u.bd _)

theorem packet_ae (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (X : PhaseHilbert) (p : 0 ≤ t) :
    ⇑(packet r f X t) =ᵐ[Species.ν] fun z => amplitude r f t z.2 * X z :=
  pack_ae ((amplitude_mask m n u p).mem X)

theorem packet_cont (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (X : PhaseHilbert) : ContinuousOn (packet r f X) (Ici 0) := by
  intro t k
  refine mask_tendsto (m:=amplitude r f) X ?_ (amplitude_mask m n u k)
    (packet_ae m n u X k) ?_
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact ⟨amplitude_mask m n u h,packet_ae m n u X h⟩
  intro y
  exact (show Continuous (fun s => amplitude r f s y) by
    unfold amplitude; fun_prop).continuousWithinAt

theorem derivative (i : ∀ y, f y * r y = g y) (y : Species.Momentum) (t : ℝ) :
    HasDerivAt (fun s => amplitude r f s y) (-(amplitude r g t y)) t := by
  unfold amplitude
  convert ((((hasDerivAt_id' t).const_mul (-(r y))).exp).const_mul (f y)) using 1
  rw [← i y]
  ring

theorem amplitude_slope (m : Measurable r) (n : ∀ y, 0 ≤ r y)
    (u : Mask f F) (v : Mask g G) (i : ∀ y, f y * r y = g y)
    (p : 0 ≤ t) (k : 0 ≤ s) (l : s ≠ t) :
    Mask (fun y => _root_.slope (fun b => amplitude r f b y) t s) G := by
  refine ⟨?_,fun y => ?_⟩
  · simp only [slope_def_field]
    exact ((amplitude_mask m n u k).meas.sub (amplitude_mask m n u p).meas).div measurable_const
  have b (x : ℝ) (a : x ∈ Ici (0:ℝ)) : ‖-amplitude r g x y‖ ≤ G := by
    rw [norm_neg,Real.norm_eq_abs]
    exact (amplitude_mask m n v a).bd y
  rw [slope_def_field,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr l))]
  exact (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (derivative i y x).hasDerivWithinAt) b p k

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
