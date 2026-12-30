/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewReferenceGapPair

/-! # Simultaneous weak compactness and lower semicontinuity of the plasma energies -/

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
namespace ReferenceGap
open WallL2
open scoped Classical ComplexConjugate
open Metric
open scoped ENNReal NNReal

variable {ι : Type} {F : Filter ι} {P Q : ι → Space → Space}
    {D H : Set Space} {E : ℝ}

def WeakField (F : Filter ι) (D : Set Space) (P : ι → Space → Space)
    (X : Space → Space) : Prop :=
  ∀ T : Space → Space, MemLp T 2 (volume.restrict D) →
    Tendsto (fun n => ∫ x in D, ⟪P n x,T x⟫) F (𝓝 (∫ x in D, ⟪X x,T x⟫))

theorem scalar {X Y : Space → Space}
    (s : MemLp X 2 (volume.restrict D)) (t : MemLp Y 2 (volume.restrict D)) :
    ⟪s.toLp X,t.toLp Y⟫ = ∫ x in D, ⟪X x,Y x⟫ := by
  rw [shell_inner]
  exact integral_congr_ae (s.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx])

theorem energy_norm {X : Space → Space} (s : MemLp X 2 (volume.restrict D)) :
    ‖s.toLp X‖^2 = bulk D X := by
  rw [← real_inner_self_eq_norm_sq,scalar]
  simp only [real_inner_self_eq_norm_sq,bulk,Load.energy]

theorem one_field [F.NeBot] (s : ∀ n, MemLp (P n) 2 (volume.restrict D))
    (b : ∀ n, bulk D (P n) ≤ E) :
    ∃ X, MemLp X 2 (volume.restrict D) ∧ ∃ G, G.NeBot ∧ G ≤ F ∧ WeakField G D P X := by
  have bd : ∀ᶠ n in F, ‖(s n).toLp (P n)‖ ≤ √E := Eventually.of_forall fun n =>
    Real.le_sqrt_of_sq_le (by rw [energy_norm]; exact b n)
  obtain ⟨y,_,G,j,g,w⟩ := WallLinear.Audit.bounded_cluster bd
  refine ⟨y,Lp.memLp y,G,j,g,?_⟩
  intro v sv
  have z : Tendsto (fun n => ⟪(s n).toLp (P n),sv.toLp v⟫) G
      (𝓝 ⟪(Lp.memLp y).toLp y,sv.toLp v⟫) := by
    simp only [Lp.toLp_coeFn,real_inner_comm (sv.toLp v) _]
    exact w (innerSL ℝ (sv.toLp v))
  simpa only [scalar] using z

private theorem minorant {X : Space → Space}
    (s : ∀ n, MemLp (P n) 2 (volume.restrict D))
    (t : MemLp X 2 (volume.restrict D)) (w : WeakField F D P X) :
    ∃ u : ι → ℝ, Tendsto u F (𝓝 (bulk D X)) ∧ ∀ n, u n ≤ bulk D (P n) := by
  have a := ((w X t).const_mul 2).sub_const (bulk D X)
  have m : 2 * (∫ x in D, ⟪X x,X x⟫) - bulk D X = bulk D X := by
    simp only [real_inner_self_eq_norm_sq,bulk,Load.energy]
    ring
  rw [m] at a
  refine ⟨_,a,?_⟩
  intro n
  have p := norm_sub_sq_real ((s n).toLp _) (t.toLp _)
  rw [energy_norm,energy_norm,scalar] at p
  linarith only [p,sq_nonneg ‖(s n).toLp _ - t.toLp _‖]

theorem two_fields [F.NeBot] (s : ∀ n, MemLp (P n) 2 (volume.restrict D))
    (t : ∀ n, MemLp (Q n) 2 (volume.restrict H))
    (b : ∀ n, bulk D (P n) + bulk H (Q n) ≤ E) :
    ∃ X Y, MemLp X 2 (volume.restrict D) ∧ MemLp Y 2 (volume.restrict H) ∧
      bulk D X + bulk H Y ≤ E ∧ ∃ G, G.NeBot ∧ G ≤ F ∧ WeakField G D P X ∧ WeakField G H Q Y := by
  obtain ⟨X,x,G,j,g,a⟩ := one_field (F := F) s
    (fun n => (le_add_of_nonneg_right (bulk_nonneg _ _)).trans (b n))
  obtain ⟨Y,y,K,k,l,c⟩ := one_field (F := G) t
    (fun n => (le_add_of_nonneg_left (bulk_nonneg _ _)).trans (b n))
  have d : WeakField K D P X := fun v h => (a v h).mono_left l
  refine ⟨X,Y,x,y,?_,K,k,l.trans g,d,c⟩
  obtain ⟨_,u,hu⟩ := minorant s x d
  obtain ⟨_,v,hv⟩ := minorant t y c
  exact le_of_tendsto (u.add v) (Eventually.of_forall fun n =>
    (add_le_add (hu n) (hv n)).trans (b n))

end ReferenceGap
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
