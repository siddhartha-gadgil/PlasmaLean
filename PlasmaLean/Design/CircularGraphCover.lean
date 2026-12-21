/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTransverseChord

/-! # Covering singular points by countably many graphs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


variable {ι : ℝ}

def GraphCover (F : ℝ × ℝ → ℝ) (ι ε : ℝ) : Prop :=
  ∃ S : Set (ℝ → ℝ), S.Countable ∧
    (∀ g ∈ S, ∀ u v, |g u-g v| ≤ ε*|u-v|) ∧
    ∀ q, ¬ DifferentiableAt ℝ F q → ∃ g ∈ S, q.1 = ι*q.2+g q.2

private theorem peak_graph (H : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (pe : 0 < ε) (ι : ℝ) :
    ∃ g : ℝ → ℝ, (∀ u v, |g u-g v| ≤ ε*|u-v|) ∧
      ∀ q ∈ U, (∀ y ∈ U, y ≠ q → Transverse ι ε (y-q) → H y < H q) →
        q.1 = ι*q.2+g q.2 := by
  let T := {q ∈ U | ∀ y ∈ U, y ≠ q → Transverse ι ε (y-q) → H y < H q}
  let f := fun q : ℝ × ℝ => q.1-ι*q.2
  have bound (x) (hx : x ∈ T) (y) (hy : y ∈ T) : |f x-f y| ≤ ε*|x.2-y.2| := by
    by_cases e : x = y
    · simp [e]
    have nt : ¬ Transverse ι ε (x-y) := by
      intro tr
      have rev : Transverse ι ε (y-x) := by simpa using tr.neg
      exact (hy.2 x hx.1 e tr).not_ge (hx.2 y hy.1 (Ne.symm e) rev).le
    rw [show f x-f y = (x-y).1-ι*(x-y).2 by simp [f]; ring]
    exact (lt_of_not_ge nt).le
  let V := Prod.snd '' T
  have pick (u : ℝ) : ∃ x : ℝ × ℝ, u ∈ V → x ∈ T ∧ x.2 = u := by
    by_cases a : u ∈ V
    · obtain ⟨x,hx,e⟩ := a
      exact ⟨x,fun _ => ⟨hx,e⟩⟩
    exact ⟨0,fun h => (a h).elim⟩
  choose X sel using pick
  have lip : LipschitzOnWith ⟨ε,pe.le⟩ (fun u => f (X u)) V := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro u hu v hv
    have e := bound _ (sel u hu).1 _ (sel v hv).1
    rw [(sel u hu).2,(sel v hv).2] at e
    rw [Real.dist_eq,Real.dist_eq]
    exact e
  obtain ⟨g,l,eq⟩ := lip.extend_real
  refine ⟨g,fun u v => by simpa [Real.dist_eq] using! l.dist_le_mul u v,?_⟩
  intro q hq b
  have mem : q.2 ∈ V := ⟨q,⟨hq,b⟩,rfl⟩
  have e := bound q ⟨hq,b⟩ _ (sel _ mem).1
  rw [(sel _ mem).2,sub_self,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at e
  rw [← eq mem]
  change q.1 = ι*q.2 + f (X q.2)
  rw [← e]
  unfold f
  ring

theorem graph_cover (pe : 0 < ε) (h : SecondBound F D R) (pd : 0 < D) (pr : 0 < R)
    (lf : LipschitzWith L F)
    (sep : ∀ q P Q, Reachable F q P → Reachable F q Q → P ≠ Q →
      ∀ v, v ≠ 0 → Transverse ι ε v → P v ≠ Q v) : GraphCover F ι ε := by
  obtain ⟨s,cs,dense⟩ := TopologicalSpace.exists_countable_dense (ℝ × ℝ →L[ℝ] ℝ)
  obtain ⟨b,cb,_,base⟩ := TopologicalSpace.exists_countable_basis (ℝ × ℝ)
  choose g bound fit using fun i : (ℝ × ℝ →L[ℝ] ℝ) × Set (ℝ × ℝ) =>
    peak_graph (fun y => F y-i.1 y) i.2 pe ι
  refine ⟨g '' (s ×ˢ b),(cs.prod cb).image g,?_,?_⟩
  · rintro _ ⟨i,_,rfl⟩
    exact bound i
  intro x nd
  obtain ⟨J,j⟩ := reachable_exists lf x
  have other : ∃ Q, Reachable F x Q ∧ Q ≠ J := by
    by_contra! uniq
    exact nd (j.differentiable_of_unique h pd pr lf uniq).differentiableAt
  obtain ⟨Q,a,n⟩ := other
  obtain ⟨M,hm,peak⟩ := corner_peak s dense h pd pr lf a j (sep x Q J a j n)
  obtain ⟨U,hu,hx,sub⟩ := base.mem_nhds_iff.mp peak
  exact ⟨_,⟨(M,U),⟨hm,hu⟩,rfl⟩,fit (M,U) x hx (fun _ hy => sub hy)⟩

theorem GraphCover.section_countable (h : GraphCover F ι ε) (u : ℝ) :
    {x : ℝ | ¬ DifferentiableAt ℝ F (x,u)}.Countable := by
  obtain ⟨S,c,_,b⟩ := h
  apply (c.image (fun g => ι*u+g u)).mono
  intro x hx
  obtain ⟨g,hg,e⟩ := b (x,u) hx
  exact ⟨g,hg,e.symm⟩

end PlasmaLean.Circular.Construction.Flow
