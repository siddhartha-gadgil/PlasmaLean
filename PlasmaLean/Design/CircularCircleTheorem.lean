/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularUniformGauge
public import PlasmaLean.Design.CircularFrameSizes
public import PlasmaLean.Design.CircularVectorSizes

/-! # The periodic small-twist circle theorem -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace CircleEquation


/-- The derivative bounds on the same correction close the iteration.
The two constants δ and ε are chosen before the twist scale and cutoff. -/
theorem correction_problem {τ : ℝ} (ht : τ ≠ 0) : CorrectionProblem τ := by
  obtain ⟨K,hK,solve⟩ := solver_exists ht
  obtain ⟨δ,M,dp,hd,hM,mt,gauge⟩ := solve.gauge ht hK
  obtain ⟨N,frames⟩ := solve.frame_sizes ht hK (by linarith : 1 ≤ M)
  obtain ⟨L,vectors⟩ := vector_sizes M τ hM mt
  let ε := min 1 (δ/columnCost)
  have cp := columnCost_pos
  have ep : 0 < ε := by unfold ε; positivity
  have small : columnCost*ε ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ cp).mp (min_le_right _ _)
  refine ⟨δ,ε,max 2 (max N L),dp,hd,ep,?_⟩
  have size : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [size.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s sz hs
  intro r hf E sm k hk Y c st
  obtain ⟨k2,rest⟩ := max_le_iff.mp hk
  obtain ⟨kn,kl⟩ := max_le_iff.mp rest
  have big : (2:ℝ) ≤ k := by exact_mod_cast k2
  have kg : (1:ℝ) ≤ k := by linarith
  let X := embed r Y
  let W := deriv X
  have dx : ∀ t, HasDerivAt X (W t) t := st.tangent.1
  obtain ⟨μ,g,jg⟩ := gauge hf hs sz.le kg (st.gauge_input hd hf.1 big sm small)
  obtain ⟨ξ,η,b,fr,bb,lx,ly,jx,jy⟩ := frames k kn st hd hf hs sm (min_le_left _ _) dx jg
  have jw : PlaneJet 258 k M W := by
    obtain ⟨x,y,_⟩ := st.tangent_jet hd big 0
    simp only [add_zero] at x y
    exact ⟨x.drop kg (by norm_num) (Nat.zero_le _) hM,
      y.drop kg (by norm_num) (Nat.zero_le _) hM⟩
  have columns (u : Plane) (hu : ‖u‖ ≤ 1) :
      PlaneJet 258 k M (fun t => fderiv ℝ E (X t) u) := by
    obtain ⟨x,y⟩ := st.columns hd hf.1 big sm u hu
    have bound : columnCost*ε ≤ M := by linarith
    exact ⟨x.drop kg (by norm_num) (Nat.zero_le _) bound,
      y.drop kg (by norm_num) (Nat.zero_le _) bound⟩
  obtain ⟨bv,cv,cl⟩ := vectors k kl jw jg.gauge (columns (1,0) (by simp [Prod.norm_def]))
    (columns up (by simp [up,Prod.norm_def])) lx ly jx jy
  exact ⟨W,ξ,_,b,dx,fr,bv,bb,cv,cl⟩

/-- A translated invariant circle with prescribed good frequency for
all sufficiently small periodic errors and nonzero twist. -/
theorem circle_theorem {τ : ℝ} (ht : τ ≠ 0) : CircleProblem τ :=
  (correction_problem ht).circle

end CircleEquation
end PlasmaLean.Circular.Construction.Flow
