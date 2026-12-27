/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingConePull
public import PlasmaLean.Design.CircularMovingConeMean
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Uniform essential bounds for low differences of the pullback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.AmbientShift

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff

variable {U : Set Space}

private def localBound (U O : Set Space) (C : ℝ) : Set (gradientSpace U) :=
  {v | ∀ᵐ x ∂volume.restrict U, x ∈ O → ‖v.val x‖ ≤ C}

private theorem local_closed (U O : Set Space) (C : ℝ) : IsClosed (localBound U O C) := by
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨z,hz,hv⟩ := mem_closure_iff_seq_limit.mp hv
  obtain ⟨m,_,am⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((continuous_subtypeVal.tendsto v).comp hv)).exists_seq_tendsto_ae
  change ∀ j, ∀ᵐ x ∂volume.restrict U, x ∈ O → ‖(z j).val x‖ ≤ C at hz
  filter_upwards [am,ae_all_iff.mpr hz] with x a b hx
  exact le_of_tendsto a.norm (Eventually.of_forall fun j => b (m j) hx)

private theorem local_convex (U O : Set Space) (C : ℝ) :
    Convex ℝ (localBound U O C) := by
  intro v hv w hw a b pa pb e
  change ∀ᵐ x ∂volume.restrict U, x ∈ O → ‖v.val x‖ ≤ C at hv
  change ∀ᵐ x ∂volume.restrict U, x ∈ O → ‖w.val x‖ ≤ C at hw
  change ∀ᵐ x ∂volume.restrict U, x ∈ O → ‖(a • v.val + b • w.val) x‖ ≤ C
  filter_upwards [hv,hw,Lp.coeFn_add (a • v.val) (b • w.val),Lp.coeFn_smul a v.val,
    Lp.coeFn_smul b w.val] with x hx hy ad av bw h
  rw [ad,Pi.add_apply,av,bw,Pi.smul_apply,Pi.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg pa,Real.norm_of_nonneg pb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx h) pa)
    (mul_le_mul_of_nonneg_left (hy h) pb)).trans_eq (by rw [← add_mul,e,one_mul])

variable (P : AmbientShift) (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    {v : gradientSpace U} {n : ℕ}

include mu inv

set_option maxHeartbeats 800000 in
theorem derivative_shift (c : ContDiffAt ℝ n (fun t => P.pullGradient U t v) 0) (t : ℝ) :
    iteratedDeriv n (fun s => P.pullGradient U s v) t =
      P.pullGradient U t (iteratedDeriv n (fun s => P.pullGradient U s v) 0) := by
  have comp (L : gradientSpace U →L[ℝ] gradientSpace U) {F : ℝ → gradientSpace U}
      (d : ContDiffAt ℝ n F 0) :
      iteratedDeriv n (L ∘ F) 0 = L (iteratedDeriv n F 0) := by
    clear c
    induction n generalizing F with
    | zero => simp
    | succ n ih =>
      have cd : ContDiffAt ℝ n (deriv F) 0 := d.derivWithin (by simp)
      have eq : deriv (L ∘ F) =ᶠ[𝓝 0] L ∘ deriv F := by
        filter_upwards [d.eventually (by simp)] with z hz
        exact (L.hasFDerivAt.comp_hasDerivAt z (hz.differentiableAt (by simp)).hasDerivAt).deriv
      rw [iteratedDeriv_succ',iteratedDeriv_succ',eq.iteratedDeriv_eq n,ih cd]
  rw [← comp (P.pullGradient U t) c]
  have e : P.pullGradient U t ∘ (fun s => P.pullGradient U s v) =
      fun s => P.pullGradient U (s+t) v := funext fun s => (P.pullGradient_add mu inv s t v).symm
  simp only [e,iteratedDeriv_comp_add_const n (fun s => P.pullGradient U s v) t,zero_add]

/-- Local H² control of just the orbit jet at zero gives an essential
supremum bound on all sufficiently fine shifted differences. -/
theorem collar_stencil {K S : Set Space}
    (cp : IsCompact K) (cs : IsCompact S) (inside : S ⊆ interior K)
    (side : ∀ x ∈ S, Cone.Side U x)
    (c : ContDiffAt ℝ n (fun t => P.pullGradient U t v) 0)
    (jet : VectorH (U ∩ K) 2 (iteratedDeriv n (fun t => P.pullGradient U t v) 0)) :
    ∃ O : Set Space, IsOpen O ∧ S ⊆ O ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : ℕ, ∀ᶠ j in atTop, ∀ᵐ x ∂volume.restrict U, x ∈ O →
        ‖(Δ_[dyStep j] ^[n] (fun t => P.pullGradient U t v) (a • dyStep j)).val x‖ ≤
          C * dyStep j ^ n := by
  obtain ⟨W,op,sw,C,pc,b⟩ := GraphMetric.vector_collar_bound mu cp cs inside side le_rfl jet
  obtain ⟨O,oo,so,d⟩ := P.pull_sup mu inv cs op sw b
  refine ⟨O,oo,so,2*C,by positivity,?_⟩
  intro a
  have h : ∀ᶠ t in 𝓝 (0:ℝ),
      iteratedDeriv n (fun s => P.pullGradient U s v) t ∈ localBound U O (2*C) := by
    filter_upwards [d] with t ht
    rw [P.derivative_shift mu inv c]
    exact ht
  filter_upwards [stencil_mem (local_convex _ _ _) (local_closed _ _ _) c h a] with j hj
  let w := Δ_[dyStep j] ^[n] (fun t => P.pullGradient U t v) (a • dyStep j)
  change ∀ᵐ x ∂volume.restrict U, x ∈ O → ‖(((dyStep j)^n)⁻¹ • w.val) x‖ ≤ 2*C at hj
  filter_upwards [hj,Lp.coeFn_smul ((dyStep j)^n)⁻¹ w.val] with x hx ex m
  specialize hx m
  have p := pow_pos (dyStep_pos j) n
  rw [ex,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_le_iff₀ p,
    mul_comm] at hx
  exact hx

end Persist.AmbientShift
end PlasmaLean.Circular.Construction.Flow
