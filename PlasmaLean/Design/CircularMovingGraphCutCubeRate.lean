/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutCube

/-! # Signed rates for the total velocity and dispersion correction -/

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
namespace Cuts

namespace Cube
open Bath.Burn.Retain
open scoped NNReal

def Varies {X : Type} [PseudoMetricSpace X] (f : ℝ → X) : Prop :=
  ∃ K : ℝ≥0, LipschitzOnWith K f I

theorem Varies.add {f g : ℝ → ℝ} (u : Varies f) (v : Varies g) :
    Varies (fun t => f t + g t) := by
  obtain ⟨K,k⟩ := u
  obtain ⟨L,l⟩ := v
  exact ⟨K+L,k.add l⟩

theorem Varies.sum {ι : Type*} {k : Finset ι} {f : ι → ℝ → ℝ}
    (h : ∀ i ∈ k, Varies (f i)) : Varies (fun t => ∑ i ∈ k, f i t) := by
  classical
  induction k using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,(LipschitzWith.const 0).lipschitzOnWith⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Varies.primitive {f : ℝ → ℝ} (u : Varies f) :
    ∃ rate : PulseRate 10, ∀ t ∈ I, f t - f 0 = rate.total t := by
  obtain ⟨K,k⟩ := u
  have ac : ∀ t ∈ I, AbsolutelyContinuousOnInterval f 0 t := by
    intro t ht
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
    rw [uIcc_of_le ht.1]
    exact k.mono (Icc_subset_Icc le_rfl ht.2)
  exact ⟨⟨deriv f,(ac 10 (right_mem_Icc.mpr (by norm_num))).intervalIntegrable_deriv⟩,
    fun t ht => (ac t ht).integral_deriv_eq_sub.symm⟩

structure Track (V : ℝ) (m : ℝ → Sample) : Prop where
  capped : ∀ t ∈ I, (m t).Capped V
  N : Varies (fun t => (m t).N)
  P : Varies (fun t => (m t).P)
  n : Varies (fun t => (m t).n)
  p : Varies (fun t => (m t).p)

variable {V : ℝ}

theorem Track.varies {m : ℝ → Sample} (a : Track V m) (pv : 0 ≤ V) :
    Varies (fun t => (m t).directed) := by
  obtain ⟨N,i⟩ := a.N
  obtain ⟨P,j⟩ := a.P
  obtain ⟨n,k⟩ := a.n
  obtain ⟨p,l⟩ := a.p
  refine ⟨⟨2*V*p + V^2*n + 4*V*(P+N*V),by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s hs
  have q := i.dist_le_mul t ht s hs
  have r := j.dist_le_mul t ht s hs
  have u := k.dist_le_mul t ht s hs
  have w := l.dist_le_mul t ht s hs
  simp only [dist_eq_norm,Real.norm_eq_abs] at q r u w ⊢
  refine ((a.capped t ht).difference (a.capped s hs) pv).trans ?_
  change _ ≤ (2*V*p + V^2*n + 4*V*(P+N*V)) * |t-s|
  linarith only [mul_le_mul_of_nonneg_left q (sq_nonneg V),mul_le_mul_of_nonneg_left r pv,
    mul_le_mul_of_nonneg_left u (sq_nonneg V),mul_le_mul_of_nonneg_left w pv]

/-- A finite family of clipped cells for all thermal species. The term X
accounts for the difference between the true kinetic energy and the
uncentered quadratic velocity measurement. -/
theorem drift {ι : Type*} (k : Finset ι) {m : ι → ℝ → Sample} {X : ℝ → ℝ}
    (v : 0 ≤ V) (q : ∀ i ∈ k, Track V (m i)) (u : Varies X) :
    ∃ rate : PulseRate 10, ∀ t ∈ I, (X t + ∑ i ∈ k, (m i t).directed) -
      (X 0 + ∑ i ∈ k, (m i 0).directed) = rate.total t :=
  (u.add (Varies.sum (k := k) (f := fun i t => (m i t).directed)
    (fun i hi => (q i hi).varies v))).primitive

end Cube
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
