/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftExtend

/-! # A common interval for particle histories across the layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

/-- A separating coordinate exists on any two nested cores. -/
theorem exists_cut (k : IsCompact (closure D)) (e : IsOpen E) (m : closure D ⊆ E) :
    ∃ φ, Cut φ D E := by
  obtain ⟨δ,o,h⟩ := k.exists_cthickening_subset_open e m
  obtain ⟨φ,d,_,s,w⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening isClosed_closure (self_subset_thickening o (closure D))
  have a : tsupport φ ⊆ cthickening δ (closure D) := by
    unfold tsupport
    rw [s]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  exact ⟨φ,by simpa using d,k.cthickening.of_isClosed_subset (isClosed_tsupport _) a,
    fun x hx => (w x).mp hx,a.trans h⟩

theorem Cut.shell_band (a : Cut φ D E) :
    {x | φ x ∈ Icc (1/10) (9/10)} ⊆ E \ closure D := by
  intro x hx
  refine ⟨a.shell (subset_closure (lt_of_lt_of_le (by norm_num) hx.1).ne'),?_⟩
  intro hy
  have q : φ x = 1 := a.core hy
  linarith only [q,hx.2]

theorem interval {K : Set Space} (p : Interior.Patch univ K P (Icc 0 T))
    (h : Continuous φ) (o : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∀ t ∈ Icc 0 τ, ∀ x, |φ (P t x) - φ x| < 1/128 := by
  let R := {z : ℝ × Space | |φ (P z.1 z.2) - φ z.2| < 1/128}
  have op : IsOpen R :=
    isOpen_lt ((h.comp p.regular.continuous).sub (h.comp continuous_snd)).abs continuous_const
  have sub : ({0} : Set ℝ) ×ˢ K ⊆ R := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    change t = 0 at ht
    simp only [R,mem_ofPred,ht,p.start,Homeomorph.refl_apply,id_eq,sub_self,abs_zero]
    norm_num
  obtain ⟨A,B,a,_,z,b,w⟩ := generalized_tube_lemma isCompact_singleton p.cp op sub
  obtain ⟨δ,l,y⟩ := Metric.mem_nhds_iff.mp (a.mem_nhds (z (mem_singleton _)))
  refine ⟨min (δ/2) T,⟨lt_min (half_pos l) o,min_le_right _ _⟩,?_⟩
  intro t ht x
  have m := le_min_iff.mp ht.2
  by_cases u : x ∈ K
  · exact w (show (t,x) ∈ A ×ˢ B from ⟨y (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact lt_of_le_of_lt m.1 (half_lt_self l)),b u⟩)
  rw [p.fixed t ⟨ht.1,m.2⟩ u,id_eq,sub_self,abs_zero]
  norm_num

/-- Constant velocity throughout the time interval gives a rigid translation,
including zero acceleration at the endpoints. -/
theorem rigid (r : Regular P) (e : P 0 = Homeomorph.refl _) (k : Convex ℝ I)
    (z : 0 ∈ I) (d : UniqueDiffOn ℝ I) (ht : t ∈ I)
    (w : ∀ s ∈ I, Material.velocity P s x = c) :
    P t x = x + t • c ∧ Material.acceleration P t x = 0 := by
  have u (s) (hs : s ∈ I) : HasDerivAt (fun y => P y x - y • c) 0 s := by
    have g := rate_R r s x
    rw [w s hs] at g
    simpa only [one_smul,sub_self] using! g.sub ((hasDerivAt_id' s).smul_const c)
  have h := equal_of_stationary k ht z u
  rw [e,Homeomorph.refl_apply,id_eq,zero_smul,sub_zero] at h
  have v : HasDerivWithinAt (fun s => Material.velocity P s x) 0 I t :=
    (hasDerivWithinAt_const t I c).congr w (w _ ht)
  exact ⟨sub_eq_iff_eq_add.mp h,
    ((rate_velocity r t x).hasDerivWithinAt.derivWithin (d t ht)).symm.trans
      (v.derivWithin (d t ht))⟩

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
