/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditUpper

/-! # The form cost of a single ambient displacement -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

def common (i o : CurvedFace) (Ψ : Space ≃ₜ Space) {Z : Space → Space}
    (c : ContDiff ℝ 1 Z) : Motion i o Ψ :=
  ⟨(component Ψ i Z,component Ψ o Z,Z,Z),show
    PlasmaMotion i o Ψ (component Ψ i Z) (component Ψ o Z) Z Z from
      ⟨c,c,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩⟩

theorem common_upper (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {Z : Space → Space} (c : ContDiff ℝ 1 Z), tsupport Z ⊆ W →
      ‖s.i (common i o Ψ c)‖^2 ≤ L * motionEnergy Z := by
  obtain ⟨L,pL,t⟩ := graph_upper u s pm hr hs
  obtain ⟨M,pM,F⟩ := costs (WallPath.inner_side v)
  obtain ⟨N,pN,G⟩ := costs (WallPath.middle_side u)
  obtain ⟨K,pK,H⟩ := costs (WallPath.outer_side u)
  let A := ‖divergenceCLM‖^2
  refine ⟨L*(M+N+K)+(γ*p*A+γ*q*A)+(ρ+σ),by unfold A; positivity,?_⟩
  intro Z c z
  have k : HasCompactSupport Z :=
    u.wall.cp.of_isClosed_subset (isClosed_tsupport _) (z.trans subset_closure)
  obtain ⟨a,b,d⟩ := F Z c k
  obtain ⟨e,f,g⟩ := G Z c k
  obtain ⟨h,_⟩ := H Z c k
  have w : WallMotion i o Ψ W (component Ψ i Z) (component Ψ o Z) Z Z Z :=
    ⟨c,c,c,z,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  apply (t (common i o Ψ c) w).trans
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add a e) h) pL)
    (add_le_add (mul_le_mul_of_nonneg_left b (mul_pos pg pp).le)
      (mul_le_mul_of_nonneg_left f (mul_pos pg pq).le)))
    (add_le_add (mul_le_mul_of_nonneg_left d hr.le)
      (mul_le_mul_of_nonneg_left g hs.le))).trans_eq ?_
  unfold A
  ring

include u in
theorem face_separation :
    range (movedPoint Ψ i) ⊆ W ∧ range (movedPoint Ψ o) ⊆ W ∧
      Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o)) := by
  have a : range i.toTestFace.map ⊆ closure (core i.R i.z) := by
    rw [i.closure_core_eq u.ref.oi]
    exact subset_union_right
  have b : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq u.ref.oo]
    exact subset_union_right
  have inc : Ψ '' closure (core o.R o.z) ⊆ W := by
    rw [Ψ.image_closure,u.outer]
    exact u.gap
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact inc (mem_image_of_mem _ (subset_closure (u.ref.nest (a (mem_range_self z)))))
  · rintro _ ⟨z,rfl⟩
    exact inc (mem_image_of_mem _ (b (mem_range_self z)))
  rw [disjoint_left]
  rintro _ ⟨z,rfl⟩ ⟨y,hy⟩
  exact pathComponentIn_subset (u.ref.nest (a (mem_range_self z))) ⟨y,Ψ.injective hy⟩

theorem separated_lift {Ψ : Space ≃ₜ Space} (r : RegularMove Ψ) (o i : CurvedFace)
    (op : IsOpen W) (s : range (movedPoint Ψ i) ⊆ W)
    (d : Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (S : Finset FaceMode) (a : FaceMode → ℂ),
      ∃ Z : Space → Space, ContDiff ℝ 1 Z ∧ tsupport Z ⊆ W ∧
        component Ψ i Z = polynomial i S a ∧ component Ψ o Z = 0 ∧ motionEnergy Z ≤ L*modeMass S a := by
  obtain ⟨L,p,t⟩ := moved_lift r i (op.sdiff (point_compact Ψ o).isClosed)
    (show range (movedPoint Ψ i) ⊆ W \ _ from fun x hx => ⟨s hx,disjoint_left.mp d hx⟩)
  refine ⟨L,p,?_⟩
  intro S a
  obtain ⟨Z,c,_,sub,e,b⟩ := t S a
  refine ⟨Z,c.of_le (by norm_num),sub.trans sdiff_subset,e,?_,b⟩
  funext y
  have m : movedPoint Ψ o y ∉ tsupport Z := fun h => (sub h).2 (mem_range_self y)
  simp [component,image_eq_zero_of_notMem_tsupport m]

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
