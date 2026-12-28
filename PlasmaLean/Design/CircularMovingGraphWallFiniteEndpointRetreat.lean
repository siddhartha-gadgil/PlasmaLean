/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEndpointPreserved

/-! # Uniformly moving a compact cell into its interior -/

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


variable {D K W : Set Space} {V B A L X : Space → Space} {T Φ : Space ≃ₜ Space}
    {δ : ℝ}

namespace Endpoint

/-- Local inward motion, tested simultaneously in time and space so that
a compactness argument gives one time for the entire closed domain. -/
def Advances (D : Set Space) (V : Space → Space) : Prop :=
  ∀ x ∈ closure D, ∀ᶠ p : ℝ × Space in 𝓝 (0,x), p.2 ∈ closure D →
    0 < p.1 → p.2 + p.1 • V p.2 ∈ interior D

theorem already_inside {x : Space} (c : Continuous V) (m : x ∈ interior D) :
    ∀ᶠ p : ℝ × Space in 𝓝 (0,x), p.2 + p.1 • V p.2 ∈ interior D := by
  have t : Continuous (fun p : ℝ × Space => p.2 + p.1 • V p.2) :=
    continuous_snd.add (continuous_fst.smul (c.comp continuous_snd))
  exact t.continuousAt.eventually (isOpen_interior.mem_nhds (by simpa using m))

theorem Advances.inter (a : Advances D V) (b : Advances K V) : Advances (D ∩ K) V := by
  intro x hx
  have l := closure_mono (inter_subset_left : D ∩ K ⊆ D)
  have r := closure_mono (inter_subset_right : D ∩ K ⊆ K)
  filter_upwards [a _ (l hx),b _ (r hx)] with p i j m t
  rw [interior_inter]
  exact ⟨i (l m) t,j (r m) t⟩

theorem Advances.retreat (a : Advances D V) (c : ContDiff ℝ 2 V)
    (cp : IsCompact (closure D)) : Retreat D := by
  let E := {p : ℝ × Space | p.2 ∈ closure D →
    0 < p.1 → p.2 + p.1 • V p.2 ∈ interior D}
  have h : ({0} : Set ℝ) ×ˢ closure D ⊆ interior E := by
    rintro ⟨t,x⟩ ⟨(ht : t = 0),hx⟩
    subst t
    exact mem_interior_iff_mem_nhds.mpr (a x hx)
  obtain ⟨U,A,op,_,zero,sub,ok⟩ := generalized_tube_lemma isCompact_singleton cp
    isOpen_interior h
  obtain ⟨r,pr,hr⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (zero (mem_singleton 0)))
  have push (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (x : Space) (hx : x ∈ closure D) :
      x + ((r/2)*t) • V x ∈ interior D := by
    have p : 0 < r/2*t := mul_pos (half_pos pr) ht.1
    have k : r/2*t ∈ U := by
      apply hr
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos p]
      exact (mul_le_of_le_one_right (half_pos pr).le ht.2).trans_lt (half_lt_self pr)
    have m : ((r/2)*t,x) ∈ E := interior_subset (ok (mem_prod.mpr ⟨k,sub hx⟩))
    exact m hx p
  refine ⟨fun p => p.2 + ((r/2)*p.1) • V p.2,
    contDiff_snd.add ((contDiff_const.mul contDiff_fst).smul (c.comp contDiff_snd)),
    fun x => by simp,?_,push 1 (right_mem_Ioc.mpr one_pos)⟩
  intro t ht x hx
  rcases ht.1.eq_or_lt with e|lt
  · simp [←e,hx]
  exact interior_subset (push t ⟨lt,ht.2⟩ x (subset_closure hx))

theorem Retreat.move {Ψ : Space ≃ₜ Space} (a : Retreat D) (reg : RegularMove Ψ) :
    Retreat (Ψ '' D) := by
  obtain ⟨R,c,z,m,k⟩ := a
  have b : ContDiff ℝ 2 Ψ.symm := reg.backward.of_le (by norm_num)
  have f : ContDiff ℝ 2 Ψ := reg.smooth.of_le (by norm_num)
  refine ⟨fun p => Ψ (R (p.1,Ψ.symm p.2)),
    f.comp (c.comp (contDiff_fst.prodMk (b.comp contDiff_snd))),fun x => by simp [z],?_,?_⟩
  · rintro t ht _ ⟨x,hx,rfl⟩
    simp only [Ψ.symm_apply_apply]
    exact mem_image_of_mem _ (m t ht x hx)
  rw [← Ψ.image_closure,← Ψ.image_interior]
  rintro _ ⟨x,hx,rfl⟩
  simp only [Ψ.symm_apply_apply]
  exact mem_image_of_mem _ (k x hx)

end Endpoint

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
