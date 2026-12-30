/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditCriterion

/-! # Signed defining functions on chosen sides of a moved sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {Ψ : Space ≃ₜ Space} {D K : Set Space} {i : CurvedFace}

open Metric

/-- Orientation here concerns the radial tube coordinate, increasing
towards the exterior. -/
def SideSign (Ψ : Space ≃ₜ Space) (i : CurvedFace) (D : Set Space) (a : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r| < ε → ∀ q,
    (Ψ (i.tube (r,q)) ∈ D ↔ 0 < a*r)

theorem both_sides (oi : i.Outward (core i.R i.z))
    (h : Ψ '' core i.R i.z = D) :
    SideSign Ψ i D (-1) ∧ SideSign Ψ i (interior Dᶜ) 1 := by
  obtain ⟨ε,pε,e⟩ := id oi
  have a (r : ℝ) (hr : |r| < ε) (q) :
      (Ψ (i.tube (r,q)) ∈ D ↔ 0 < -1*r) ∧
      (Ψ (i.tube (r,q)) ∈ interior Dᶜ ↔ 0 < 1*r) := by
    rw [← h,interior_compl,← Ψ.image_closure,Ψ.injective.mem_set_image,
      mem_compl_iff,Ψ.injective.mem_set_image,one_mul,neg_one_mul]
    rcases lt_trichotomy r 0 with b|b|b
    · have u := (e (-r) ⟨neg_pos.mpr b,by simpa [abs_of_neg b] using hr⟩ q).1
      rw [neg_neg] at u
      exact ⟨iff_of_true u (neg_pos.mpr b),
        iff_of_false (fun v => v (subset_closure u)) (not_lt.mpr b.le)⟩
    · subst r
      have m : i.tube (0,q) ∈ range i.toTestFace.map :=
        ⟨q,by simp [CurvedFace.tube,CurvedFace.ray]⟩
      have c : i.tube (0,q) ∈ closure (core i.R i.z) := by
        rw [i.closure_core_eq oi]
        exact Or.inr m
      simp [disjoint_right.mp i.core_off m,c]
    have u := (e r ⟨b,by simpa [abs_of_pos b] using hr⟩ q).2
    exact ⟨iff_of_false (fun v => u (subset_closure v)) (not_lt.mpr (neg_nonpos.mpr b.le)),
      iff_of_true u b⟩
  exact ⟨⟨ε,pε,fun r hr q => (a r hr q).1⟩,ε,pε,fun r hr q => (a r hr q).2⟩

def Radial (Ψ : Space ≃ₜ Space) (i : CurvedFace) (d : Space → ℝ) (a : ℝ) : Prop :=
  ∀ q : Plane, ∀ᶠ z : BoxPoint in 𝓝 (0,q), d (Ψ (i.tube z)) = a*z.1

theorem defining (r : RegularMove Ψ) {a : ℝ} (h : SideSign Ψ i D a)
    (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ i))) :
    ∃ d : Space → ℝ, ContDiff ℝ 2 d ∧ (∀ x ∈ K, d x = 1) ∧
      (∀ x ∈ D, 0 < d x) ∧ Radial Ψ i d a := by
  obtain ⟨ε,pε,t⟩ := h
  have b : Disjoint (Ψ ⁻¹' K) (range i.toTestFace.map) := by
    rw [disjoint_left]
    rintro _ m ⟨z,rfl⟩
    exact disjoint_left.mp off m (mem_range_self z)
  obtain ⟨δ,pδ,s,e⟩ := i.compact_tube (ck.preimage Ψ.continuous) b pε
  let w : ContDiffBump (0 : ℝ) := ⟨δ/2/2,δ/2,half_pos (half_pos pδ),half_lt_self (half_pos pδ)⟩
  let g (z : BoxPoint) := w z.1*(a*z.1-1)
  have c : ContDiff ℝ 2 g :=
    ((show ContDiff ℝ 2 w from w.contDiff).comp contDiff_fst).mul
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have z (y : ℝ) (hy : δ/2 ≤ |y|) (q : Plane) : g (y,q) = 0 := by
    have u : w y = 0 := w.zero_of_le_dist (by simpa [Real.dist_eq,w] using hy)
    simp [g,u]
  obtain ⟨f,cf,_,zf,eq,sup⟩ := e g c (fun _ => ⟨fun _ _ => rfl,fun _ _ => rfl⟩) z
  refine ⟨fun x => 1+f (Ψ.symm x),contDiff_const.add (cf.comp
    (r.backward.of_le (by norm_num))),?_,?_,?_⟩
  · intro x hx
    dsimp only
    rw [zf _ (show Ψ.symm x ∈ Ψ ⁻¹' K by simpa using hx),add_zero]
  · intro x hx
    dsimp only
    by_cases m : Ψ.symm x ∈ tsupport f
    · obtain ⟨⟨v,q⟩,⟨u,_⟩,h⟩ := sup m
      have l : |v| < δ := (abs_le.mpr u).trans_lt (half_lt_self pδ)
      have p := (t v (l.trans s) q).mp (by rw [h,Ψ.apply_symm_apply]; exact hx)
      rw [← h,eq v l q]
      change 0 < 1+w v*(a*v-1)
      rcases w.nonneg (x:=v) |>.eq_or_lt with m|m
      · rw [← m,zero_mul,add_zero]
        exact one_pos
      linarith only [mul_pos m p,w.le_one (x:=v)]
    rw [image_eq_zero_of_notMem_tsupport m,add_zero]
    exact one_pos
  intro q
  filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds
      (show |((0:ℝ),q).1| < δ by simpa using pδ)),
    (w.eventuallyEq_one.comp_tendsto (continuousAt_fst (p := ((0:ℝ),q))))] with y hy wy
  rw [Ψ.symm_apply_apply,eq y.1 hy y.2]
  change 1+w y.1*(a*y.1-1) = _
  rw [show w y.1 = 1 from wy,one_mul]
  ring

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
