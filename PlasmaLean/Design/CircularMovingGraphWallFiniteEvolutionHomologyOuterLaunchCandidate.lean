/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRelabel

/-! # A compactly supported extension with a prescribed initial velocity -/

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


/-- Only the normal component of the launch velocity is prescribed.
The sheet may develop an arbitrary later shape. -/
def Normal (Ψ : Space ≃ₜ Space) (o : CurvedFace) (Q : ℝ → Space ≃ₜ Space)
    (V : Space → Space) :=
  ∀ y, let x := movedPoint Ψ o y
       ⟪V x - Material.velocity Q 0 x,movedNormal Ψ o y⟫ = 0

structure Candidate (E W : Set Space) (Q : ℝ → Space ≃ₜ Space)
    (V : Space → Space) (A : ℝ → Space → Space) : Prop where
  smooth : ContDiff ℝ 2 (Function.uncurry A)
  zero : A 0 = 0
  initial : ∀ x ∈ closure E, HasDerivAt (fun t => A t x) (V x) 0
  support : ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ t, tsupport (A t) ⊆ K
  covered : ∀ᶠ t in 𝓝 (0:ℝ), (id + A t) '' frontier E ⊆ Q t '' frontier E

variable {Q : ℝ → Space ≃ₜ Space}

include u

theorem candidate (q : Regular Q) (z : Q 0 = Homeomorph.refl _)
    (c : ContDiff ℝ 2 V) (h : Normal Ψ o Q V) :
    ∃ A, Candidate (core v.S v.w) W Q V A := by
  obtain ⟨P,a⟩ := retract u
  have k := v.dom.outer.periodicTorus.isCompact_range_torusMap
  obtain ⟨χ,d,r,j⟩ := a.cut k
  obtain ⟨φ,b⟩ := Drift.exists_cut v.dom.co u.wall.op u.gap
  let A := fun (t : ℝ) (x : Space) => φ x • (t • V x + χ x • offset P Q V t (P x))
  refine ⟨A,?_,?_,?_,?_,?_⟩
  · have g : ContDiff ℝ 2 φ := b.smooth.of_le (by norm_num)
    exact (g.comp contDiff_snd).smul ((contDiff_fst.smul (c.comp contDiff_snd)).add
      ((d.comp contDiff_snd).smul ((smooth_offset a q c).comp
        (contDiff_fst.prodMk (a.smooth.comp contDiff_snd)))))
  · funext x
    by_cases i : χ x = 0
    · simp [A,i]
    have y := a.returns (j (subset_tsupport χ i))
    simp [A,offset,seek,z,y]
  · intro x hx
    have e : HasDerivAt (fun t : ℝ => t • V x) (V x) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const (V x)
    change HasDerivAt (fun t : ℝ => φ x • (t • V x + χ x • offset P Q V t (P x))) (V x) 0
    simp only [b.core hx,Pi.one_apply,one_smul]
    by_cases i : χ x = 0
    · simp only [i,zero_smul,add_zero]; exact e
    have n : ∀ y, let x := Forms.torusMap v.S v.w y
                  ⟪V x - Material.velocity Q 0 x,movedNormal Ψ o y⟫ = 0 := by
      rw [← u.last]; exact h
    have l := offset_rate u a q z n (j (subset_tsupport χ i))
    have g := e.fun_add (l.const_smul (χ x))
    rw [smul_zero,add_zero] at g
    exact g
  · exact ⟨_,b.compact.isCompact,b.shell,fun t => tsupport_smul_subset_left φ
      (fun x => t • V x + χ x • offset P Q V t (P x))⟩
  filter_upwards [labels a q z c k] with t ht
  rintro _ ⟨x,hx,rfl⟩
  have i := (Faces.last u).symm.subset hx
  refine ⟨_,(Faces.last u).subset (ht _ i),?_⟩
  simp only [Pi.add_apply,id,A,b.core (frontier_subset_closure hx),r i,Pi.one_apply,
    one_smul,a.returns i,offset]
  abel

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
