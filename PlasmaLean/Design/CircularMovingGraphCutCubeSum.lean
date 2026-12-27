/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutCubeDensity

/-! # Additive measured energy and its signed time derivative -/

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

/-- One global dispersion correction X and finitely many pairs of
thermal species and fixed measuring cells. -/
structure Correction (ι : Type*) where
  k : Finset ι
  c : ι → Cell
  X : ℝ → Space → ℝ

namespace Correction

variable {ι : Type*}

def bulk (u : Correction ι) (D : Set Space) (t : ℝ) :=
  mass D u.X t + ∑ i ∈ u.k, ((u.c i).read D t).directed

def directed (u : Correction ι) (t : ℝ) (x : Space) :=
  ∑ i ∈ u.k, (u.c i).density t x

def thermal (u : Correction ι) (lab : ℝ → Space → ℝ) (t : ℝ) (x : Space) :=
  lab t x - u.X t x - u.directed t x

structure Valid (u : Correction ι) (W : Set Space) (V : ℝ) : Prop where
  positive : 0 ≤ V
  dispersion : Weak W u.X
  cells : ∀ i ∈ u.k, (u.c i).Valid W V

variable {u : Correction ι} {W D : Set Space} {V t : ℝ} {lab : ℝ → Space → ℝ}

theorem Valid.primitive (a : u.Valid W V) (d : Regular D) (sub : D ⊆ W) :
    ∃ p : PulseRate 10, ∀ t ∈ I, u.bulk D t - u.bulk D 0 = p.total t := by
  apply drift u.k (m := fun i => (u.c i).read D) a.positive _ (a.dispersion.varies d sub)
  intro i hi
  have e := a.cells i hi
  exact e.moments.track d e.reg e.sub

theorem Valid.directed_int (a : u.Valid W V) (d : Regular D) (ht : t ∈ I) :
    IntegrableOn (u.directed t) D := by
  exact integrable_finsetSum _ fun _ hi => (a.cells _ hi).integrable d ht

theorem Valid.directed_eq (a : u.Valid W V) (d : Regular D) (ht : t ∈ I) :
    mass D u.directed t = ∑ i ∈ u.k, ((u.c i).read D t).directed := by
  unfold mass directed
  rw [integral_finsetSum u.k (fun _ hi => (a.cells _ hi).integrable d ht)]
  exact Finset.sum_congr rfl (fun _ hi => (a.cells _ hi).integral d ht)

theorem Valid.thermal_integral (a : u.Valid W V) (d : Regular D) (sub : D ⊆ W)
    (ht : t ∈ I) (l : IntegrableOn (lab t) D) :
    mass D (u.thermal lab) t = mass D lab t - u.bulk D t := by
  obtain ⟨M,_,_,b⟩ := a.dispersion
  have q := b.density t ht
  have e : IntegrableOn (u.X t) D := IntegrableOn.of_bound d.bd.measure_lt_top
    q.1.aestronglyMeasurable M (q.2.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)))
  rw [bulk,← a.directed_eq d ht]
  simp only [mass,thermal]
  have z : IntegrableOn (fun x => lab t x - u.X t x) D := l.sub e
  rw [integral_sub z (a.directed_int d ht),integral_sub l e,sub_add_eq_sub_sub]

theorem Valid.measurable (a : u.Valid W V) (ht : t ∈ I) : Measurable (u.directed t) :=
  Finset.measurable_sum _ (fun _ hi => (a.cells _ hi).measurable ht)

theorem quiet {x : Space}
    (q : ∀ i ∈ u.k, x ∈ (u.c i).F → ∀ᵐ y ∂volume.restrict (u.c i).F, (u.c i).J t y = 0) :
    u.directed t x = 0 :=
  Finset.sum_eq_zero fun i hi => Cell.zero_of_quiet (q i hi)

open scoped Classical

/-- At most four nonzero terms at any point, one cell for each thermal
species. This keeps the bound independent of the number of cells. -/
def Four (u : Correction ι) : Prop :=
  ∀ x : Space, (u.k.filter (fun i => x ∈ (u.c i).F)).card ≤ 4

theorem Valid.maximum (a : u.Valid W V) (f : Four u) (ht : t ∈ I)
    {N : ℝ} (pn : 0 ≤ N) {x : Space}
    (cap : ∀ i ∈ u.k, x ∈ (u.c i).F →
      (u.c i).ρ t x ∈ Icc (0:ℝ) N ∧ ‖(u.c i).J t x‖ ≤ (u.c i).ρ t x * V) :
    ‖u.directed t x‖ ≤ 12*N*V^2 := by
  let q := u.k.filter (fun i => x ∈ (u.c i).F)
  have e : u.directed t x = ∑ i ∈ q, (u.c i).density t x := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i hi hn
    exact indicator_of_notMem (fun hx => hn (Finset.mem_filter.mpr ⟨hi,hx⟩)) _
  rw [e]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _i ∈ q, 3*N*V^2) ?_ ?_)
  · refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨h,m⟩ := Finset.mem_filter.mp hi
    exact (a.cells i h).limit a.positive ht (cap i h m)
  rw [Finset.sum_const,nsmul_eq_mul]
  have b : (q.card : ℝ) ≤ 4 := by exact_mod_cast f x
  exact (mul_le_mul_of_nonneg_right b (by positivity)).trans_eq (by ring)

end Correction

end Cube
end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
