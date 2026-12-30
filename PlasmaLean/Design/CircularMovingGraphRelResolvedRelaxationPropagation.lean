/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationModulus

/-! # Comparison of the retarded Maxwell integral with a current profile -/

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

theorem propagation (i : IntervalIntegrable I volume 0 t) :
    IntervalIntegrable (fun s => free (t-s) (I s)) volume 0 t ∧
      forced 0 I t = ∫ s in (0:ℝ)..t, free (t-s) (I s) := by
  let P := (free t).toContinuousLinearMap
  have g : (fun s => free (t-s) (I s)) = (fun s => P (free (-s) (I s))) := by
    funext s
    rw [sub_eq_add_neg,MaxwellGroup.group]
    rfl
  have a := back_int i
  rw [g,forced,interaction,zero_add,P.intervalIntegral_comp_comm a]
  exact ⟨⟨P.integrable_comp a.1,P.integrable_comp a.2⟩,rfl⟩

theorem propagated_error {H : ℝ → MaxwellGroup.State} (pt : 0 < t)
    (i : IntervalIntegrable I volume 0 t) (j : IntervalIntegrable H volume 0 t)
    (a : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) t), ‖free (t-s) (I s) - H s‖ ≤ K) :
    ‖t⁻¹ • forced 0 I t - t⁻¹ • (∫ s in (0:ℝ)..t, H s)‖ ≤ K := by
  obtain ⟨k,u⟩ := propagation i
  have g : ∀ᵐ s, s ∈ Ι (0:ℝ) t → ‖free (t-s) (I s) - H s‖ ≤ K := by
    rw [uIoc_of_le pt.le]
    exact (ae_restrict_iff' measurableSet_Ioc).mp a
  have b := intervalIntegral.norm_integral_le_of_norm_le_const_ae g
  rw [intervalIntegral.integral_sub k j,sub_zero,abs_of_pos pt] at b
  rw [u,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pt).le,inv_mul_le_iff₀ pt]
  rwa [mul_comm t]

include l

theorem average_scaled (i : Fin 6) (v : ℝ) (p : 0 < t) :
    average l i (v*t) = t⁻¹ • ∫ s in (0:ℝ)..t, response l i (v*s) := by
  have a := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1)
    (fun s => response l i (v*s)) p.ne'
  simpa only [average,mul_zero,mul_one,mul_assoc] using a

def profile (x y : ℝ) := average l 0 x + average l 2 y

theorem profile_scaled (p : 0 < t) (h : ∀ i, 0 ≤ α i) :
    profile l (α 0*t) (α 2*t) = t⁻¹ • ∫ s in (0:ℝ)..t, deficit l α s := by
  rw [profile,average_scaled l _ _ p,average_scaled l _ _ p,← smul_add,
    ← intervalIntegral.integral_add (interval l 0 (h 0) p.le) (interval l 2 (h 2) p.le)]
  rfl

end Relaxation

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
