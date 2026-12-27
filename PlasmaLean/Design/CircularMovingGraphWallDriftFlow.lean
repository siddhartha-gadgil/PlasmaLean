/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallJump
public import TauCeti.Dynamics.Flow.OfLipschitz

/-! # A tangential flow preserving the moved interface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace NNReal
namespace WallPath
open Fields.QSRank


variable (P : _root_.Flow ℝ Space) {S : Set Space} {Z : Space → Space}

private theorem stationary (cp : ContDiff ℝ 2 (Function.uncurry P))
    (dp : ∀ x, HasDerivAt (fun r => P r x) (Z x) 0)
    {c : ℝ → Space} {y : Space} (cy : c 0 = y) (dc : HasDerivAt c (Z y) 0)
    (t r : ℝ) :
    HasDerivAt (fun u : ℝ => P (-((r+u)*t)) (c (u*t))) 0 0 := by
  let f (u : ℝ) := -((r+u)*t)
  let a (u : ℝ) := u*t
  have da : HasDerivAt a t 0 := by simpa [a] using (hasDerivAt_id' (0:ℝ)).mul_const t
  have df : HasDerivAt f (-t) 0 := by
    simpa [f,Pi.neg_def] using (((hasDerivAt_id' (0:ℝ)).const_add r).mul_const t).neg
  have h : HasDerivAt (fun u => c (a u)) (t • Z y) 0 :=
    (show HasDerivAt c (Z y) (a 0) by simpa [a]).scomp 0 da
  have k : HasDerivAt (fun u => P (a u) y) (t • Z y) 0 :=
    (show HasDerivAt (fun s => P s y) (Z y) (a 0) by simpa [a] using dp y).scomp 0 da
  have d := (cp.differentiable (by norm_num) (f 0,y)).hasFDerivAt
  have e : (fun u => Function.uncurry P (f u,P (a u) y)) = fun _ => P (-(r*t)) y := by
    funext u
    rw [Function.uncurry_apply_pair,← P.map_add,show f u + a u = -(r*t) by unfold f a; ring]
  have d₁ : HasFDerivAt (Function.uncurry P) (fderiv ℝ (Function.uncurry P) (f 0,y)) (f 0,c (a 0)) := by simpa [a,cy] using d
  have d₂ : HasFDerivAt (Function.uncurry P) (fderiv ℝ (Function.uncurry P) (f 0,y))
      (f 0,P (a 0) y) := by simpa [a,P.map_zero_apply] using d
  have eq := (d₂.comp_hasDerivAt (l := Function.uncurry P) 0 (df.prodMk k)).unique
    (show HasDerivAt (fun u => Function.uncurry P (f u,P (a u) y)) 0 0 by
      rw [e]; exact hasDerivAt_const _ _)
  have res := d₁.comp_hasDerivAt (l := Function.uncurry P) 0 (df.prodMk h)
  rw [eq] at res
  exact res

/-- A time penalty at the minimum of the backward distance forces a contact
on the final slice. This only requires first-order curves in the closed set. -/
theorem flow_maps (cp : ContDiff ℝ 2 (Function.uncurry P))
    (dp : ∀ x, HasDerivAt (fun r => P r x) (Z x) 0)
    (cs : IsCompact S)
    (tan : ∀ y ∈ S, ∃ c : ℝ → Space, c 0 = y ∧ HasDerivAt c (Z y) 0 ∧ ∀ s, c s ∈ S)
    (t : ℝ) : MapsTo (P t) S S := by
  intro x hx
  by_contra bad
  have ct : Continuous (fun y => ‖P (-t) y - x‖^2) :=
    ((cp.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm.pow 2
  obtain ⟨z,hz,mz⟩ := cs.exists_isMinOn ⟨x,hx⟩ ct.continuousOn
  have nz : P (-t) z - x ≠ 0 := by
    intro e
    apply bad
    rw [← sub_eq_zero.mp e,← P.map_add,add_neg_cancel,P.map_zero_apply]
    exact hz
  let ε := ‖P (-t) z - x‖^2 / 2
  have pos : 0 < ε := by unfold ε; positivity
  let g (a : ℝ × Space) := ‖P (-(a.1*t)) a.2 - x‖^2 - ε*a.1
  have cg : Continuous g :=
    (((cp.continuous.comp ((continuous_fst.mul continuous_const).neg.prodMk
      continuous_snd)).sub continuous_const).norm.pow 2).sub (continuous_const.mul continuous_fst)
  have hx' : (0,x) ∈ Icc (-1:ℝ) 1 ×ˢ S := ⟨by norm_num,hx⟩
  obtain ⟨⟨r,y⟩,⟨hr,hy⟩,m⟩ := (isCompact_Icc.prod cs).exists_isMinOn ⟨_,hx'⟩ cg.continuousOn
  have le : ‖P (-(r*t)) y - x‖^2 - ε*r ≤ 0 := by
    simpa [g,P.map_zero_apply] using (show g (r,y) ≤ g (0,x) from m hx')
  have lo : -1 < r := by nlinarith [sq_nonneg ‖P (-(r*t)) y - x‖]
  have hi : r < 1 := by
    refine lt_of_le_of_ne hr.2 ?_
    intro er
    rw [er,one_mul,mul_one] at le
    have l : 2*ε ≤ ‖P (-t) y - x‖^2 := by
      simpa [ε,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using (show ‖P (-t) z - x‖^2 ≤ ‖P (-t) y - x‖^2 from mz hy)
    linarith
  obtain ⟨c,cy,dc,sc⟩ := tan y hy
  have loc : IsLocalMin (fun u => g (r+u,c (u*t))) 0 := by
    have h : Tendsto (fun u : ℝ => r+u) (𝓝 0) (𝓝 r) := by
      simpa [Pi.add_def] using ((continuous_const (y := r)).add continuous_id).tendsto (0:ℝ)
    filter_upwards [h.eventually (Icc_mem_nhds lo hi)] with u hu
    simpa only [add_zero,zero_mul,cy] using (show g (r,y) ≤ g (r+u,c (u*t)) from m ⟨hu,sc _⟩)
  have d := ((stationary P cp dp cy dc t r).sub_const x).norm_sq.sub
    (((hasDerivAt_id' (0:ℝ)).const_add r).const_mul ε)
  have e := loc.hasDerivAt_eq_zero d
  simp only [inner_zero_right,mul_zero,mul_one,zero_sub] at e
  linarith

end WallPath
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
