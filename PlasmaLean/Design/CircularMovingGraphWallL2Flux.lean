/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Gap

/-! # Physical L² flux variations tested on closed forms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {B A : Map3} {X Y Z F G J : Space → Space}
    {P Q W D : Set Space} {f g : Label} {E : ℝ}

/-- The orientations use heights along the outward normal of the inner
body at each interface. No pointwise trace of an L² field is taken. -/
structure Flux (A B : Map3) (X Y Z : Space → Space) (P Q W : Set Space)
    (f g : Label) (F G J : Space → Space) : Prop where
  core : MemLp F 2 (volume.restrict P)
  shell : MemLp G 2 (volume.restrict (Q \ closure P))
  exterior : MemLp J 2 (volume.restrict (W \ closure Q))
  first : ∀ T, ClosedTest (closure P) T →
    (∫ x in P, ⟪F x,T x⟫) = -facePair A X f T
  middle : ∀ T, ClosedTest (closure (Q \ closure P)) T →
    (∫ x in Q \ closure P, ⟪G x,T x⟫) = facePair A Y f T - facePair B Y g T
  last : ∀ T, ClosedTest (closure (W \ closure Q)) T →
    (∫ x in W \ closure Q, ⟪J x,T x⟫) = facePair B Z g T

/-- Twice the magnetic variation energy, in magnetic units. -/
def magnetic (P Q W : Set Space) (F G J : Space → Space) :=
  Load.energy P F + Load.energy (Q \ closure P) G + Load.energy (W \ closure Q) J

private theorem narrow {T : Space → Space} (d : P ⊆ D)
    (h : ClosedTest (closure D) T) : ClosedTest (closure P) T := by
  obtain ⟨U,o,s,c,v⟩ := h
  exact ⟨U,o,(closure_mono d).trans s,c,v⟩

private theorem cauchy {T : Space → Space} (d : P ⊆ D)
    (cp : IsCompact (closure D)) (m : MemLp F 2 (volume.restrict P))
    (test : ClosedTest (closure D) T) (le : Load.energy P F ≤ E) :
    (∫ x in P, ⟪F x,T x⟫)^2 ≤ E * ∫ x in D, ‖T x‖^2 := by
  have r := (test.mem cp).mono_measure (Measure.restrict_mono subset_closure le_rfl)
  have n := r.mono_measure (Measure.restrict_mono d le_rfl)
  have pair {R S : Space → Space} (a : MemLp R 2 (volume.restrict P))
      (b : MemLp S 2 (volume.restrict P)) :
      ⟪a.toLp R,b.toLp S⟫ = ∫ x in P, ⟪R x,S x⟫ := by
    rw [shell_inner]
    exact integral_congr_ae (a.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (m.toLp _) (n.toLp _)) 2
  rw [sq_abs,mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    pair m n,pair m m,pair n n] at h
  simp only [real_inner_self_eq_norm_sq] at h
  have ep : 0 ≤ E := le_trans (integral_nonneg fun _ => sq_nonneg _) le
  refine h.trans (mul_le_mul le ?_ (integral_nonneg fun _ => sq_nonneg _) ep)
  exact setIntegral_mono_set r.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => @d _)

theorem Flux.tests (h : Flux A B X Y Z P Q W f g F G J)
    (cp : IsCompact (closure P)) (cq : IsCompact (closure Q)) (cw : IsCompact (closure W)) :
    WallTests A B X Y Z P Q W f g (magnetic P Q W F G J) := by
  have mid : IsCompact (closure (Q \ P)) :=
    cq.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have out : IsCompact (closure (W \ Q)) :=
    cw.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  have sub (U V : Set Space) : U \ closure V ⊆ U \ V :=
    fun _ h => ⟨h.1,fun x => h.2 (subset_closure x)⟩
  have pos (R : Set Space) (b : Space → Space) : 0 ≤ Load.energy R b :=
    integral_nonneg fun _ => sq_nonneg _
  have a := pos P F
  have b := pos (Q \ closure P) G
  have c := pos (W \ closure Q) J
  refine ⟨add_nonneg (add_nonneg a b) c,?_,?_,?_⟩
  · intro T t
    rw [← neg_sq,← h.first T t]
    exact cauchy Subset.rfl cp h.core t
      ((le_add_of_nonneg_right b).trans (le_add_of_nonneg_right c))
  · intro T t
    rw [← h.middle T (narrow (sub Q P) t)]
    exact cauchy (sub Q P) mid h.shell t
      ((le_add_of_nonneg_left a).trans (le_add_of_nonneg_right c))
  · intro T t
    rw [← h.last T (narrow (sub W Q) t)]
    exact cauchy (sub W Q) out h.exterior t (le_add_of_nonneg_left (add_nonneg a b))

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
