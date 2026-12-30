/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularSlope

/-! # The launch current is a compact solenoidal field vanishing at zero gas fraction -/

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



theorem open_fraction {O : Set Space} (o : IsOpen O) (p : 0 < w) (z : Space) :
    z ∈ thickening w O ↔ 0 < fraction w O z := by
  constructor
  · intro a
    obtain ⟨y,h,k⟩ := mem_thickening_iff.mp a
    refine lt_of_le_of_ne (Mollifier.range p O z).1 ?_
    intro e
    let f := fun x => Mollifier.density w (z-x)
    have c : Continuous f := (Mollifier.smooth w).continuous.comp (continuous_const.sub continuous_id)
    have u : 0 ≤ᵐ[volume.restrict O] f := Eventually.of_forall fun _ => Mollifier.nonneg p _
    have b : f =ᵐ[volume.restrict O] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae u (Mollifier.shift p z).integrableOn).mp e.symm
    have g := Measure.eqOn_of_ae_eq b c.continuousOn continuousOn_const
      (by rw [o.interior_eq]; exact subset_closure)
    exact (Mollifier.positive p (show ‖z-y‖ < w by rwa [← dist_eq_norm])).ne' (g h)
  intro h
  by_contra g
  apply h.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem o.measurableSet] with y hy
  exact Mollifier.zero p (le_of_not_gt fun t => g
    (mem_thickening_iff.mpr ⟨y,hy,by rwa [dist_eq_norm]⟩))

theorem region_open (v : Device τ β) (Λ : ℝ) : IsOpen (expand Λ (outsideRegion v)) :=
  v.v.dom.oo.preimage (by fun_prop : Continuous (fun x : Space => Λ⁻¹ • x))

include d in
theorem launch_current (k : ℝ) :
    let j := fun z => k • (J.state w Λ (S (w/Λ))).current z
    ContDiff ℝ 1 j ∧ HasCompactSupport j ∧ (∀ z, fieldDiv j z = 0) ∧
      ∀ z, fraction w (expand Λ (outsideRegion v)) z = 0 → j z = 0 := by
  intro j
  have a : ContDiff ℝ 2 (Traces.physical v w Λ) := d.initial.field.of_le (by simp)
  have e : (J.state w Λ (S (w/Λ))).current = fieldCurl (Traces.physical v w Λ) :=
    funext (J.physical_source _ d.width d.length)
  have s : ContDiff ℝ 1 (fieldCurl (Traces.physical v w Λ)) := by
    have eq : fieldCurl (Traces.physical v w Λ) = curlCLM ∘ fderiv ℝ (Traces.physical v w Λ) := by
      funext z
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [eq]
    exact curlCLM.contDiff.comp (a.fderiv_right (by norm_num))
  have zero (z : Space) (h : ∀ p, launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,p) = 0) :
      j z = 0 := by
    unfold j
    rw [e,← d.initial.current]
    simp only [particleCurrent,h,zero_smul,integral_zero,smul_zero]
  refine ⟨(contDiff_const (c:=k)).smul (e.symm ▸ s),?_,?_,?_⟩
  · apply hasCompactSupport_of_vanish (d.initial.compact.image continuous_fst)
    intro z h
    exact zero z fun p => by_contra fun g => h ⟨(z,p),subset_closure g,rfl⟩
  · intro z
    rw [Velocity.div_scale,e,curl_solenoidal a,mul_zero]
  intro z h
  have m : z ∉ gas v w Λ :=
    fun q => ((open_fraction (region_open v Λ) d.width z).mp q).ne' h
  exact zero z fun p => by_contra fun u => m (d.initial.support _ u).1

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
