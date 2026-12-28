/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceCases
public import PlasmaLean.Design.CircularMovingGraphRelCapTraceMag
public import PlasmaLean.Design.CircularMovingGraphCutTube
public import PlasmaLean.Design.CircularMovingGraphMovedActual

/-! # Uniform clearance away from the limiting sheets -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace PlanarCap
variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {L : ℕ → ℝ} {c d : ℕ → Space} {w : Space} {q : Plane}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ}

def LocalSide (I : Set Space) (a : Space) (R : ℝ) : Prop :=
  ball a R ⊆ I ∨ Disjoint (ball a R) I

theorem two_sides {a x n : Space} {R : ℝ} (m : x ∈ ball a R) (h : n ≠ 0)
    {I : Set Space} (s : LocalSide I a R)
    (e : ∀ᵐ y, y ∈ I ↔ y ∈ insidePlane n (-x)) : False := by
  have u : ∀ᶠ y in 𝓝 x, y ∈ ball a R := isOpen_ball.mem_nhds m
  have b (v : Space) : ∃ t : ℝ, 0 < t ∧ x+t • v ∈ ball a R := by
    have c : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    have w : ∀ᶠ t in 𝓝[>] (0:ℝ), x+t • v ∈ ball a R :=
      (c.continuousAt.continuousWithinAt).eventually (by simpa only [zero_smul,add_zero] using u)
    exact ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and w).exists
  have p := real_inner_self_pos.mpr h
  have ct : Continuous (fun y => ⟪n,-x+y⟫) := by fun_prop
  rcases s with l|l
  · obtain ⟨t,ht,j⟩ := b (-n)
    have d : ⟪n,-x+(x+t • (-n))⟫ < 0 := by
      rw [neg_add_cancel_left,real_inner_smul_right,inner_neg_right]
      exact mul_neg_of_pos_of_neg ht (neg_lt_zero.mpr p)
    apply ((isOpen_ball.inter (isOpen_lt ct continuous_const)).measure_pos volume ⟨_,j,d⟩).ne'
    apply measure_mono_null _ e
    exact fun y hy k => hy.2.not_gt (k.mp (l hy.1))
  obtain ⟨t,ht,j⟩ := b n
  have d : 0 < ⟪n,-x+(x+t • n)⟫ := by
    rw [neg_add_cancel_left,real_inner_smul_right]
    exact mul_pos ht p
  apply ((isOpen_ball.inter (isOpen_lt continuous_const ct)).measure_pos volume ⟨_,j,d⟩).ne'
  apply measure_mono_null _ e
  exact fun y hy k => disjoint_left.mp l hy.1 (k.mpr hy.2)

theorem surface_sub (i : CurvedFace) (oi : i.Outward (core i.R i.z)) (Ψ : Space ≃ₜ Space) :
    range (movedPoint Ψ i) ⊆ frontier (Ψ '' core i.R i.z) := by
  rw [← Ψ.image_frontier]
  rintro _ ⟨q,rfl⟩
  refine ⟨i.toTestFace.map q,⟨?_,fun h => ?_⟩,rfl⟩
  · rw [i.closure_core_eq oi]
    exact .inr ⟨q,rfl⟩
  exact pathComponentIn_subset (interior_subset h) ⟨q,rfl⟩

def FixedSide (L : ℕ → ℝ) (y : ℕ → Space) (O I : Set Space) :=
  ∀ᵐ x, ∀ᶠ n in atTop, (Dilation.back (L n) (y n+x) ∈ O ↔ x ∈ I)

theorem clear_surface {O I : Set Space} {a : Space} {J R : ℝ} {y : ℕ → Space}
    (oi : i.Outward (core i.R i.z)) (reg : RegularMove Ψ) (op : IsOpen O)
    (dom : Ψ '' core i.R i.z = O) (cp : IsCompact (closure O))
    (p : Tendsto L atTop atTop) (pl : ∀ n, 0 < L n)
    (s : FixedSide L y O I) (u : LocalSide I a R) (j : J < R) :
    ∀ᶠ n in atTop, ∀ x ∈ closedBall (y n+a) J, Dilation.back (L n) x ∉ frontier O := by
  by_contra! f
  obtain ⟨φ,l,w⟩ := extraction_of_frequently_atTop f
  choose x b g using w
  have h (n) : (Dilation.back (L (φ n)) (x n),x n-y (φ n)) ∈
      frontier O ×ˢ closedBall a J := by
    refine ⟨g n,?_⟩
    rw [mem_closedBall,dist_eq_norm,sub_sub]
    have v := b n
    rw [mem_closedBall,dist_eq_norm] at v
    exact v
  have k : IsCompact (frontier O) := cp.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨⟨z,w⟩,⟨jz,jw⟩,σ,t,q⟩ := (k.prod (isCompact_closedBall a J)).tendsto_subseq
    (x:=fun n => (Dilation.back (L (φ n)) (x n),x n-y (φ n))) h
  rw [← dom,← Ψ.image_frontier] at jz
  obtain ⟨z,gz,rfl⟩ := jz
  obtain ⟨v,rfl⟩ := frontier_core oi gz
  let r := φ ∘ σ
  let c' := fun n => Dilation.back (L (r n)) (x (σ n))
  let d' := fun n => -(x (σ n)-y (r n))
  have b' : Tendsto d' atTop (𝓝 (-w)) := (continuous_snd.continuousAt.tendsto.comp q).neg
  have a' : Tendsto c' atTop (𝓝 (movedPoint Ψ i v)) := continuous_fst.continuousAt.tendsto.comp q
  have tr := (l.comp t).tendsto_atTop
  have side' := side i oi reg v op dom (p.comp tr) a' b' (fun n => g (σ n))
  have eq : center (L ∘ r) c' d' = y ∘ r := by
    funext n
    simp only [center,Function.comp_apply,c',d',Dilation.back,smul_inv_smul₀ (pl _).ne']
    abel
  unfold SideLimit zoom at side'
  rw [eq] at side'
  apply two_sides (closedBall_subset_ball j jw) (reg.conormal_ne i v) u
  filter_upwards [side',s] with z h₁ h₂
  obtain ⟨_,a,b⟩ := (h₁.and (tr.eventually h₂)).exists
  exact b.symm.trans a
theorem fixed_clear {y : ℕ → Space} {a : Space} {I O : Set Space} {ε : ℕ → ℝ} {J R : ℝ}
    (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C)
    (p : Tendsto L atTop atTop) (pl : ∀ n, 0 < L n)
    (si : FixedSide L y (core v.R v.z) I) (so : FixedSide L y (core v.S v.w) O)
    (li : LocalSide I a R) (lo : LocalSide O a R)
    (j : J < R) (sm : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n in atTop, closedBall (y n+a) (J+ε n) ⊆ Dilation.back (L n) ⁻¹' away v := by
  obtain ⟨d,b,h⟩ := exists_between j
  filter_upwards [clear_surface u.ref.oi u.reg v.dom.oi u.inner v.dom.ci p pl si li h,
    clear_surface u.ref.oo u.reg v.dom.oo u.outer v.dom.co p pl so lo h,
    sm.eventually (gt_mem_nhds (sub_pos.mpr b))] with n a₁ a₂ e x hx
  have m := closedBall_subset_closedBall (show J+ε n ≤ d by linarith) hx
  change Dilation.back (L n) x ∉ range (torusMap v.R v.z) ∪ range (torusMap v.S v.w)
  rw [← u.first,← u.last]
  rw [← u.inner] at a₁
  rw [← u.outer] at a₂
  exact fun q => q.elim (fun z => a₁ x m (surface_sub _ u.ref.oi Ψ z))
    (fun z => a₂ x m (surface_sub _ u.ref.oo Ψ z))

end PlanarCap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
