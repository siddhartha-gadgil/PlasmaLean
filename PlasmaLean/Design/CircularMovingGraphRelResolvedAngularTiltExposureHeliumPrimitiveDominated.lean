/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMask

/-! # Strong limits of bounded momentum masks -/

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

/-- Convergence of uniformly bounded multipliers applied to a fixed phase density.
Representatives can differ on a parameter-dependent null set. -/
theorem mask_tendsto {l : Filter ℝ} [l.IsCountablyGenerated]
    {Y : ℝ → PhaseHilbert} {V : PhaseHilbert} {m : ℝ → Species.Momentum → ℝ}
    (X : PhaseHilbert) (a : ∀ᶠ t in l, Mask (m t) F ∧
      ⇑(Y t) =ᵐ[Species.ν] fun z => m t z.2 * X z)
    (b : Mask f F) (v : ⇑V =ᵐ[Species.ν] fun z => f z.2 * X z)
    (c : ∀ y, Tendsto (fun t => m t y) l (𝓝 (f y))) :
    Tendsto Y l (𝓝 V) := by
  let D (t : ℝ) (z : Species.Phase) := (m t z.2 * X z - f z.2 * X z)^2
  have lim : Tendsto (fun t => ∫ z, D t z ∂Species.ν) l (𝓝 (∫ _z, (0:ℝ) ∂Species.ν)) := by

    apply tendsto_integral_filter_of_dominated_convergence (fun z => (F+F)^2*(X z)^2)
    · filter_upwards [a] with t k
      exact ((k.1.mem X).sub (b.mem X)).integrable_sq.aestronglyMeasurable
    · filter_upwards [a] with t k
      filter_upwards with z
      unfold D
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sub_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact sq_le_sq.mpr (((abs_sub ..).trans (add_le_add (k.1.bd _) (b.bd _))).trans
        (le_abs_self _))
    · exact (Lp.memLp X).integrable_sq.const_mul _
    filter_upwards with z
    have j := (((c z.2).mul (tendsto_const_nhds (x:=X z))).sub
      (tendsto_const_nhds (x:=f z.2 * X z))).pow 2
    simpa only [D,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using j
  rw [integral_zero] at lim
  have w : Tendsto (fun t => ‖Y t - V‖^2) l (𝓝 0) := by
    refine lim.congr' ?_
    filter_upwards [a] with t k
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Y t) V,k.2,v] with z j r u
    rw [real_inner_self_eq_norm_sq,j,Pi.sub_apply,r,u,Real.norm_eq_abs,sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using w.sqrt

end Helium


end Exposure
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
