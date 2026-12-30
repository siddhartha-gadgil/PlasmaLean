/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularReadingLinear

/-! # Uniform convergence of the observed quartic electric law over the unit sphere -/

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

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)



set_option maxHeartbeats 500000 in
theorem angular_stable {E : Type} [TopologicalSpace E]
    (q : Space × E → ℝ) (h : Continuous q) (B : E) (p : 0 < δ) :
    ∀ᶠ A in 𝓝 B, ∀ e : Space, ‖e‖ = 1 → |4*q (e,A) - 4*q (e,B)| < δ := by
  let f := fun z : Space × E => |4*q z - 4*q (z.1,B)|
  have g : Continuous (fun z : Space × E => q (z.1,B)) :=
    by
      have k : Continuous (fun z : Space × E => (z.1,B)) :=
        continuous_fst.prodMk continuous_const
      have g := h.comp k
      simp only [Function.comp_def] at g
      exact g
  have c : Continuous f :=
    ((continuous_const.mul h).sub (continuous_const.mul g)).abs
  let K := sphere (0:Space) 1
  let H := {z | f z < δ}
  have m : K ×ˢ {B} ⊆ H := by
    intro z h
    have i : z.2 = B := h.2
    change f z < δ
    have j : (z.1,B) = z := Prod.ext rfl i.symm
    simpa only [f,j,sub_self,abs_zero] using p
  obtain ⟨U,V,_,o,u,v,a⟩ := generalized_tube_lemma (isCompact_sphere _ _) isCompact_singleton
    (isOpen_lt c continuous_const) m
  filter_upwards [o.mem_nhds (v (mem_singleton B))] with A y e n
  exact a (show (e,A) ∈ U ×ˢ V from ⟨u (mem_sphere_zero_iff_norm.mpr n),y⟩)

theorem price_stable (B : MaxwellGroup.State) (p : 0 < δ) :
    ∀ᶠ A in 𝓝 B, ∀ e : Space, ‖e‖ = 1 → |4*price D e A - 4*price D e B| < δ :=
  angular_stable _ (price_continuous D) B p

theorem price_half (B : MaxwellGroup.State) :
    4 * price D e ((2:ℝ)⁻¹ • (-B)) = price D e B := by
  rw [price,price,map_smul,map_neg,norm_smul,norm_neg,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  ring

theorem price_exact (t : ℝ) :
    4 * price D e ((t^2)⁻¹ •
      project (forced (field v d.width d.length) (fun s => -d.evolution.J s) t)) =
        joules d D e t / t^4 := by
  rw [price,map_smul,probe_project,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (t^2)⁻¹),joules,
    ← probe_integral,mul_pow,inv_pow,← pow_mul]
  norm_num
  ring

theorem uniform_quartic (h : CurrentSlope d.evolution.J (current₀ d) B) (p : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e : Space, ‖e‖ = 1 →
      |joules d D e t / t^4 - price D e B| < δ := by
  filter_upwards [(electric_quadratic d h).eventually (price_stable D _ p)] with t a e n
  rw [← price_exact, ← price_half D e B]
  exact a e n

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
