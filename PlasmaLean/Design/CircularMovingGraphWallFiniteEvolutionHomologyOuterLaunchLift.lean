/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchCompatibility

/-! # Exact vacuum relabeling for every interior lift -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


variable {Q : ℝ → Space ≃ₜ Space}

/-- The complement of an open set's boundary is dense and has exactly
the same boundary. It is useful as a carrier for prescribing the entire
velocity of an auxiliary chart. -/
theorem porous {E : Set Space} (e : IsOpen E) :
    closure (frontier E)ᶜ = univ ∧ frontier (frontier E)ᶜ = frontier E := by
  have a : interior (frontier E) = ∅ := by
    rw [← frontier_compl]
    exact interior_frontier e.isClosed_compl
  rw [closure_compl,a,compl_empty,frontier_compl,frontier,isClosed_frontier.closure_eq,a,
    sdiff_empty]
  exact ⟨rfl,rfl⟩

include u

theorem full_candidate (q : Regular Q) (z : Q 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 2 V) (k₀ : HasCompactSupport V) (s₀ : tsupport V ⊆ W)
    (h : Normal Ψ o Q V) :
    ∃ A, Candidate (frontier (core v.S v.w))ᶜ W Q V A := by
  obtain ⟨P,a⟩ := retract u
  have k := v.dom.outer.periodicTorus.isCompact_range_torusMap
  obtain ⟨χ,d,r,j⟩ := a.cut k
  obtain ⟨φ,b⟩ := Drift.exists_cut v.dom.co u.wall.op u.gap
  let A := fun (t : ℝ) (x : Space) => t • V x + φ x • χ x • offset P Q V t (P x)
  refine ⟨A,?_,?_,?_,?_,?_⟩
  · have g : ContDiff ℝ 2 φ := b.smooth.of_le (by norm_num)
    exact (contDiff_fst.smul (c.comp contDiff_snd)).add
      ((g.comp contDiff_snd).smul ((d.comp contDiff_snd).smul ((smooth_offset a q c).comp
        (contDiff_fst.prodMk (a.smooth.comp contDiff_snd)))))
  · funext x
    by_cases i : χ x = 0
    · simp [A,i]
    have y := a.returns (j (subset_tsupport χ i))
    simp [A,offset,seek,z,y]
  · intro x _
    have e : HasDerivAt (fun t : ℝ => t • V x) (V x) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (V x)
    change HasDerivAt (fun t : ℝ => t • V x + φ x • χ x • offset P Q V t (P x)) (V x) 0
    by_cases i : χ x = 0
    · simp only [i,zero_smul,smul_zero,add_zero]; exact e
    have n : ∀ y, let x := Forms.torusMap v.S v.w y
                  ⟪V x - Material.velocity Q 0 x,movedNormal Ψ o y⟫ = 0 := by
      rw [← u.last]; exact h
    have l := offset_rate u a q z n (j (subset_tsupport χ i))
    have g := e.fun_add ((l.const_smul (χ x)).const_smul (φ x))
    rw [smul_zero,smul_zero,add_zero] at g
    exact g
  · refine ⟨_,k₀.isCompact.union b.compact.isCompact,union_subset s₀ b.shell,fun t => ?_⟩
    exact (tsupport_add (fun x => t • V x) (fun x => φ x • χ x • offset P Q V t (P x))).trans
      (union_subset_union (tsupport_smul_subset_right (fun _ => t) V)
        (tsupport_smul_subset_left φ _))
  rw [(porous v.dom.oo).2]
  filter_upwards [labels a q z c k] with t ht
  rintro _ ⟨x,hx,rfl⟩
  have i := (Faces.last u).symm.subset hx
  refine ⟨_,(Faces.last u).subset (ht _ i),?_⟩
  simp only [Pi.add_apply,id,A,b.core (frontier_subset_closure hx),r i,Pi.one_apply,
    one_smul,a.returns i,offset]
  abel

/-- The vacuum chart can have any smooth compactly supported initial
velocity extending the normal velocity of the physical sheet. -/
theorem full_extension (q : Regular Q) (z : Q 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 2 V) (k : HasCompactSupport V) (s : tsupport V ⊆ W)
    (h : Normal Ψ o Q V) :
    ∃ R, Extension (core v.S v.w) W Q V R ∧ Material.velocity R 0 = V := by
  obtain ⟨_,a⟩ := full_candidate u q z c k s h
  obtain ⟨R,e⟩ := a.extend
  obtain ⟨d,f⟩ := porous v.dom.oo
  have i := e.initial
  have j := e.covered
  rw [d,eqOn_univ] at i
  rw [f] at j
  exact ⟨R,⟨e.regular,e.base,fun x _ => congrFun i x,e.charts,e.support,e.size,j⟩,i⟩

theorem balanced_lift (w : Solution v H W μ p q ρ σ γ m I)
    (hn : IsPreconnected I) (z : 0 ∈ I) (n : I.Nontrivial)
    (c : ContDiff ℝ 2 V) (k : HasCompactSupport V) (s : tsupport V ⊆ W)
    (h : trace Ψ o V = trace Ψ o (Material.velocity m.shell 0)) :
    Balanced u (Material.velocity m.shell 0) V γ := by
  have a : Normal Ψ o m.shell V := by
    intro y
    dsimp only
    rw [inner_sub_left,sub_eq_zero]
    exact congrFun h y
  obtain ⟨_,e,r⟩ := full_extension u w.motion.shell w.launch.2.1 c k s a
  exact r ▸ e.balanced u w hn z n

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
