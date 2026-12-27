/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallStrainExtension

/-! # Linear physical strain maps at a conducting wall -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

private theorem region {R : Set Space} (cp : IsCompact (closure R))
    (ae : ∀ᵐ y ∂volume.restrict R, y ∈ interior R) (x : ShellL2 R)
    (test : ∀ a : Space → Space, ContDiff ℝ 1 a → HasCompactSupport a → (∀ y, y ∉ interior R → a y = 0) →
      ∀ m : MemLp a 2 (volume.restrict R), ⟪x,m.toLp a⟫ = 0) : x = 0 := by
  have c : Strong R (fun _ => (x : Space → Space)) x := by
    refine ⟨fun _ => Lp.memLp x,?_⟩
    have e : (Lp.memLp x).toLp x = x := Lp.ext (Lp.memLp x).coeFn_toLp
    simp [e]
  apply c.test_zero cp ae
  intro a ca k s
  rw [← shell_inner x (mem cp ca.continuous),test a ca k (by intro y hy; by_contra h; exact hy (interior_maximal ((subset_closure : Function.support a ⊆ tsupport a).trans s) ca.continuous.isOpen_support h))]
  exact tendsto_const_nhds

include u in
theorem off_core (z : Plane) : movedPoint Ψ i z ∉ Core v := by
  unfold Core
  rw [← u.inner]
  rintro ⟨x,m,e⟩
  exact disjoint_left.mp i.core_off.symm (mem_range_self z)
    ((show x = i.toTestFace.map z from Ψ.injective e) ▸ m)

include u in
theorem off_mid (z : Plane) : movedPoint Ψ o z ∉ Middle v := by
  unfold Middle
  rw [← u.outer]
  rintro ⟨⟨x,m,e⟩,_⟩
  exact disjoint_left.mp o.core_off.symm (mem_range_self z)
    ((show x = o.toTestFace.map z from Ψ.injective e) ▸ m)

include u in
theorem first_mid (z : Plane) : movedPoint Ψ i z ∉ interior (Middle v) := by
  unfold Middle
  rw [Set.sdiff_eq,interior_inter,interior_compl,← u.inner,← Ψ.image_closure,
    i.closure_core_eq u.ref.oi]
  exact fun h => h.2 (mem_image_of_mem _ (Or.inr (mem_range_self z)))


include u in
theorem mass_dense (hr : 0 < ρ) (hs : 0 < σ) : DenseRange (mass i o Ψ v ρ σ) := by
  let L := mass i o Ψ v ρ σ
  suffices h : L.range.topologicalClosure = ⊤ by
    apply denseRange_iff_closure_range.mpr
    exact congrArg (fun S : Submodule ℝ (Dilation.KineticSpace v) => (S : Set (Dilation.KineticSpace v))) h
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  have eq (a : Motion i o Ψ) :
      √ρ * ⟪z.fst,plasmaX i o Ψ v a⟫ + √σ * ⟪z.snd,plasmaY i o Ψ v a⟫ = 0 := by
    have e := (Submodule.mem_orthogonal L.range z).mp hz _ ⟨a,rfl⟩
    rw [real_inner_comm,WithLp.prod_inner_apply] at e
    rw [← real_inner_smul_right,← real_inner_smul_right]
    exact e
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  apply Prod.ext
  · have ae : ∀ᵐ y ∂volume.restrict (Core v), y ∈ interior (Core v) := by
      unfold Core
      rw [v.dom.oi.interior_eq]
      exact ae_restrict_mem v.dom.oi.measurableSet
    apply region v.dom.ci ae z.fst
    intro a c _ off m
    have d : PlasmaMotion i o Ψ 0 0 a 0 := by
      refine ⟨c,contDiff_const,?_,by simp,by simp⟩
      intro w
      rw [off _ (fun h => off_core u w (interior_subset h)),inner_zero_left]
      rfl
    let α : Motion i o Ψ := ⟨(0,0,a,0),d⟩
    have f := eq α
    have x : plasmaX i o Ψ v α = m.toLp a := rfl
    have y : plasmaY i o Ψ v α = 0 := MemLp.toLp_zero (mem (cp_middle v) (continuous_const (y := (0:Space))))
    rw [x,y,inner_zero_right,mul_zero,add_zero] at f
    exact (mul_eq_zero.mp f).resolve_left (Real.sqrt_pos.mpr hr).ne'
  · have ae := middle_ae i u.ref.oi u.reg u.inner v.dom.oi v.dom.oo
    apply region (cp_middle v) ae z.snd
    intro a c _ off m
    have d : PlasmaMotion i o Ψ 0 0 0 a := by
      refine ⟨contDiff_const,c,by simp,?_,?_⟩
      · intro w
        rw [off _ (first_mid u w),inner_zero_left]
        rfl
      intro w
      rw [off _ (fun h => off_mid u w (interior_subset h)),inner_zero_left]
      rfl
    let α : Motion i o Ψ := ⟨(0,0,0,a),d⟩
    have f := eq α
    have x : plasmaX i o Ψ v α = 0 := MemLp.toLp_zero (mem v.dom.ci (continuous_const (y := (0:Space))))
    have y : plasmaY i o Ψ v α = m.toLp a := rfl
    rw [x,y,inner_zero_right,mul_zero,zero_add] at f
    exact (mul_eq_zero.mp f).resolve_left (Real.sqrt_pos.mpr hs).ne'

theorem dense (hr : 0 < ρ) (hs : 0 < σ) : DenseRange s.j := by
  intro x
  apply closure_mono _ (mass_dense u hr hs x)
  rintro y ⟨a,rfl⟩
  exact ⟨s.i a,s.lift a⟩

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
