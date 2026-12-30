/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditInward

/-! # A uniform inward cone on the closed plasma region -/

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

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space}

open Metric

theorem offset_near (c : Collar D B d) (a : Continuous V) {x v : Space}
    (h : x ∈ closure D) (m : x ∈ frontier D → 0 < fderiv ℝ d x (V x + v)) :
    ∀ᶠ z : ℝ × Space × Space in 𝓝 (0,x,v), 0 < z.1 → z.2.1 ∈ closure D →
      offset V z.1 z.2.1 z.2.2 ∈ interior D := by
  let F (z : ℝ × Space × Space) := offset V z.1 z.2.1 z.2.2
  have t : Continuous F := by unfold F offset; fun_prop
  have l : F (0,x,v) = x := by simp [F,offset]
  have u : Tendsto F (𝓝 (0,x,v)) (𝓝 x) := by simpa only [l] using t.tendsto (0,x,v)
  by_cases k : x ∈ interior D
  · exact (u.eventually (isOpen_interior.mem_nhds k)).mono fun _ h _ _ => h
  have g := c.edge x ⟨h,k⟩
  let J (z : ℝ × Space × Space) := fderiv ℝ d (F z) (V z.2.1 + z.2.2)
  have cj : Continuous J := ((c.smooth.continuous_fderiv (by norm_num)).comp t).clm_apply
    ((a.comp continuous_snd.fst).add continuous_snd.snd)
  have p : 0 < J (0,x,v) := by unfold J; rw [l]; exact m ⟨h,k⟩
  have e := cj.continuousAt.eventually (lt_mem_nhds p)
  rw [nhds_prod_eq,eventually_prod_iff] at e
  obtain ⟨A,hA,B,hB,q⟩ := e
  obtain ⟨δ,pδ,s⟩ := Metric.mem_nhds_iff.mp hA
  filter_upwards [u.eventually g.inside,
    (continuousAt_snd (p:=(0,x,v)) : ContinuousAt Prod.snd ((0:ℝ),x,v)).eventually hB,
    (continuousAt_fst (p:=((0:ℝ),x,v))).eventually (gt_mem_nhds pδ)] with z hz bz dz
  intro p hy
  apply hz
  apply positive_offset c hy p
  intro w hw
  exact q (s (show w ∈ ball (0:ℝ) δ from by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hw.1]
    exact hw.2.trans dz)) bz

def Centered (D : Set Space) (V : Space → Space) (t : ℝ) : Prop :=
  ∀ y ∈ closure D, closedBall (y + t • V y) t ⊆ interior D

theorem Collar.cone (cp : IsCompact (closure D)) (c : Collar D B d) :
    ∃ V : Space → Space, ContDiff ℝ 1 V ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), Centered D V t := by
  obtain ⟨V,r,h⟩ := c.inward cp
  let P (t : ℝ) (z : Space × Space) :=
    0 < t → z.1 ∈ closure D → offset V t z.1 z.2 ∈ interior D
  have k := cp.prod (isCompact_closedBall (0 : Space) 1)
  have e := k.eventually_forall_of_forall_eventually (x₀:=(0:ℝ)) (P:=P)
    (fun z hz => offset_near c r.continuous hz.1 (fun hx => h _ hx _ hz.2))
  refine ⟨V,r,?_⟩
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht pt
  have p : 0 < t := pt
  intro y hy x hx
  let v := t⁻¹ • (x-(y+t • V y))
  have m : v ∈ closedBall (0:Space) 1 := by
    rw [mem_closedBall,dist_zero_right]
    unfold v
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos p,inv_mul_le_iff₀ p,mul_one]
    exact mem_closedBall_iff_norm.mp hx
  have w : offset V t y v ∈ interior D := ht (y,v) ⟨hy,m⟩ p hy
  rwa [offset,smul_add,← add_assoc,show t • v = x-(y+t • V y) from
    smul_inv_smul₀ p.ne' _,add_sub_cancel] at w

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
