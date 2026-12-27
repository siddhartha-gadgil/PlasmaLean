/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedSize
public import PlasmaLean.Design.CircularMovingGraphRelRetardedSphereBound

/-! # Uniform zeroth order estimates on the cone -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile} {K : Space → ℝ} {L : ℝ}

/-- The cost of a mass-one spatial probe only uses the volume of the momentum cutoff. -/
theorem phase_bound (ik : Integrable K) (nk : (∫ x, |K x|) ≤ 1) (a : Space) {D : ℝ}
    (d : 0 ≤ D) {g : Phase → ℝ}
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0)
    (h : ∀ᵐ z ∂ν, z.2.2 ∈ closedBall 0 L → ‖g z‖ ≤ |K (z.1-a)| * D) :
    |∫ z, g z ∂ν| ≤ Species.μ.real (allSlots L) * D := by
  have me : MeasurableSet (allSlots L) := MeasurableSet.univ.prod measurableSet_closedBall
  have i : IntegrableOn (fun _ => D) (allSlots L) Species.μ := integrableOn_const (allSlots_finite L)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((ik.abs.comp_sub_right a).mul_prod (i.integrable_indicator me)) ?_).trans ?_
  · filter_upwards [off,h] with z hz v
    by_cases l : z.2.2 ∈ closedBall (0:Space) L
    · rw [indicator_of_mem (show z.2 ∈ allSlots L from ⟨mem_univ _,l⟩)]
      exact v l
    simp [hz l,indicator_of_notMem (show z.2 ∉ allSlots L from fun g => l g.2)]
  change (∫ z : Phase, |K (z.1-a)| *
    (allSlots L).indicator (fun _ => D) z.2 ∂volume.prod Species.μ) ≤ _
  rw [integral_prod_mul (fun x => |K (x-a)|),
    integral_sub_right_eq_self (fun x => |K x|),integral_indicator me,setIntegral_const,smul_eq_mul]
  exact mul_le_of_le_one_left (by positivity) nk

theorem normal_bounds (pm : ∀ i, 0 < m i) (e : Smooth b) (cc : ∀ i, Continuous (c i))
    (L : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i (w : Ray) (p : Space), p ∈ closedBall 0 L →
      |c i p| ≤ A ∧ |normal m b i w p| ≤ A ∧ ‖fderiv ℝ (normal m b i w) p‖ ≤ A := by
  let N i := Function.uncurry (normal m b i)
  let J := ContinuousLinearMap.inr ℝ Space Space
  have dj (i) (w p : Space) : fderiv ℝ (normal m b i w) p =
      (fderiv ℝ (N i) (w,p)).comp J := by
    have s : HasFDerivAt (fun x : Space => (w,x)) J p :=
      (hasFDerivAt_const w p).prodMk (hasFDerivAt_id p)
    exact ((((normal_smooth pm e i).differentiable (by norm_num) (w,p)).hasFDerivAt).comp p s).fderiv
  have h (i) : Continuous (fun z : Space × Space => (c i z.2,N i z,(fderiv ℝ (N i) z).comp J)) :=
    ((cc i).comp continuous_snd).prodMk (((normal_smooth pm e i).continuous).prodMk
      (((normal_smooth pm e i).continuous_fderiv (by norm_num)).clm_comp continuous_const))
  choose d l using fun i => ((isCompact_sphere (0:Space) 1).prod
    (isCompact_closedBall (0:Space) L)).exists_bound_of_continuousOn (h i).continuousOn
  refine ⟨‖d‖,norm_nonneg _,fun i w x hx => ?_⟩
  have r := (l i (w,x) ⟨w.property,hx⟩).trans ((le_abs_self _).trans (norm_le_pi_norm d i))
  rw [dj]
  simpa only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,N,Function.uncurry] using r

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
