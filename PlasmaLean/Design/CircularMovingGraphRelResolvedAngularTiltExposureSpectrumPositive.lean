/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumGate

/-! # A one-sided testing inequality with a signed source -/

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
namespace Spectrum

open Plane
variable {κ : Space → ℝ} {A P Q j : Space → Space} {h g : ℝ → ℝ}
    {D a C η : ℝ} {e : Space}

set_option maxHeartbeats 450000 in
theorem positive {f : Space → ℝ}
    (cj : ContDiff ℝ 1 j) (kj : HasCompactSupport j) (dj : ∀ z, fieldDiv j z = 0)
    (s : ∀ x, 0 ≤ level e D x → ContDiffAt ℝ 1 A x) (ka : HasCompactSupport A)
    (p : ∀ x, 0 ≤ level e D x → 0 ≤ ⟪A x,e⟫)
    (q : ∀ᵐ x ∂volume, 0 ≤ level e D x → 0 ≤ fieldDiv A x + ⟪e,j x⟫ + f x)
    (k : Continuous κ) (m : ∃ x, 0 < level e D x ∧ 0 < κ x)
    (g : ∀ x, 0 < level e D x → 0 < κ x → 0 < ⟪A x,e⟫)
    (i : Integrable (fun x => Plane.bump (level e D x) * f x)) :
    0 < ∫ x, Plane.bump (level e D x) * f x := by
  let Y := test e D A j
  let w := fun x => Plane.bump (level e D x) * f x
  have c : ContDiff ℝ 1 Y := test_smooth cj s
  have b : HasCompactSupport Y :=
    (ka.smul_left (f:=Plane.bump ∘ level e D)).add (kj.smul_left (f:=integ Plane.bump ∘ level e D))
  have u : 0 ≤ᵐ[volume] fieldDiv Y + w := by
    filter_upwards [q] with y hy
    change 0 ≤ fieldDiv (test e D A j) y + Plane.bump (level e D y) * f y
    rw [test_div cj dj s,add_assoc,← mul_add]
    rcases le_total 0 (level e D y) with l|l
    · exact add_nonneg (mul_nonneg (le_max_right _ _) (p y l))
        (mul_nonneg (bump_nonneg l) (hy l))
    rw [max_eq_right l,bump_zero l]
    simp
  have r := integrable_fieldDiv c (show IsCompact (tsupport Y) from b)
    (fun _ l => image_eq_zero_of_notMem_tsupport l)
  have a : (∫ x, (fieldDiv Y + w) x) = ∫ x, Plane.bump (level e D x) * f x := by
    rw [integral_add' r i,integral_fieldDiv_eq_zero c b,zero_add]
  rw [← a]
  refine lt_of_le_of_ne (integral_nonneg_of_ae u) fun y => ?_
  have t := (integral_eq_zero_iff_of_nonneg_ae u (r.add i)).mp y.symm
  let U := {x | 0 < level e D x} ∩ {x | 0 < κ x}
  have o : IsOpen U := (isOpen_lt continuous_const (level_smooth e D).continuous).inter
    (isOpen_lt continuous_const k)
  have l : ∀ᵐ x ∂volume, x ∉ U := by
    filter_upwards [q,t] with x hx tx
    rintro ⟨v,a⟩
    change 0 < level e D x at v
    change fieldDiv (test e D A j) x + Plane.bump (level e D x) * f x = 0 at tx
    rw [test_div cj dj s,add_assoc,← mul_add] at tx
    exact (add_pos_of_pos_of_nonneg
      (mul_pos (lt_max_of_lt_left v) (g _ v a)) (mul_nonneg (bump_nonneg v.le)
        (hx v.le))).ne tx.symm
  exact (o.measure_pos volume m).ne' (by simpa [ae_iff] using l)

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
