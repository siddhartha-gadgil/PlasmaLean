/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierMixed
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedStart
public import PlasmaLean.Design.CircularMovingGraphRelColumnPairedZero

/-! # Mixed-rate inequality with the launch cost included -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {P₀ η A ε α : ℝ}
    {v : ℝ → ℝ} {i : Fin 6} {S : Set Y} {W W' : ℝ → Y × Y → ℝ}

def depth (α η : ℝ) (y : Y) := if α = 0 then 1 else radius η y

theorem depth_pos (α η : ℝ) (y : Y) : 0 < depth α η y := by
  unfold depth
  split
  · exact one_pos
  exact radius_pos _ _

def work (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α η : ℝ)
    (W W' : ℝ → Y × Y → ℝ) (t : ℝ) (x : Y × Y) :=
  adjoint α η (W t) (W' t) (speciesFlow r i t) x *
    phi (depth α η x.1) (increment η (speciesPhase r i t) x) +
    W t x * |increment η (slice (Q i) t) x|

theorem from_positive {I C : ℝ} (pos : 0 < α)
    (h : PairedBound r Q i α η P₀ A C W W')
    (b : initialIntegral l r₀ Z i η W ≤ I) :
    0 ≤ total T (work r Q i α η W W') +
      3 * Absorption.base α A (fieldBound i e M P D T par) P₀ * total T W + (I+C) := by
  have eq : total T (work r Q i α η W W') = rawIntegral r Q i α η W W' := by
    unfold work rawIntegral Absorption.principal
    simp only [depth,ite_eq_right pos.ne']
  rw [eq]
  unfold PairedBound at h
  linarith only [h,b]

theorem from_zero {I : ℝ} (test : Absorption.Test T η P₀ A S W W')
    (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (law : ∀ s, 0 < s → angle i s = 0)
    (b : (∫ x, W 0 x * phi 1 (increment η (Translate.seedProfile l r₀ Z i) x)) ≤ I) :
    0 ≤ total T (work r Q i 0 η W W') + I := by
  have m := zero_bound r test i src law
  simp only [total,work,depth,ite_true,adjoint,coefficient,softRate,zero_div,
    zero_mul,add_zero]
  exact neg_le_iff_add_nonneg.mp ((neg_le_neg b).trans m)

theorem budget (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (rate : Fin 6 → ℝ) (p : ∀ i, 0 ≤ rate i)
    (law : ∀ i s, 0 < s → angle i s = rate i/s^3)
    (cap : 0 < P₀) (A : ℝ) (i : Fin 6)
    (cl : ContDiff ℝ 1 (fun q => l.val (i,q)))
    (cr : ContDiff ℝ 1 (fun q => r₀.val (i,q))) :
    ∃ C H₀ : ℝ, 0 ≤ C ∧
      ∀ {η ε S W W' v}, Absorption.Test T η P₀ A S W W' → η ≤ ε → ε ≤ 1 →
        Accept (rate i) ε v → Absorption.Dominated T η v W →
        0 ≤ total T (work r Q i (rate i) η W W') + H₀ * total T W + C * (1+log (1/ε)) := by
  obtain ⟨I,hI,s⟩ := Start.seed_cost l r₀ i cap cl cr
  rcases (p i).eq_or_lt with z|pos
  · refine ⟨I,0,hI,fun {_ _ _ _ _ _} t j u a b => ?_⟩
    have pe := lt_of_lt_of_le (t.band 0 ⟨le_rfl,r.pt.le⟩).width j
    rw [← z,zero_mul,add_zero]
    exact from_zero r t src (fun _ ps => by rw [law _ _ ps,← z,zero_div])
      (s t r.pt.le pe u a.kind b Z).2
  obtain ⟨C,hC,m⟩ := both_bounds r src rate p law cap.le
  refine ⟨I+C,3*Absorption.base (rate i) A (fieldBound i e M P D T par) P₀,
    add_nonneg hI hC,fun {_ _ _ _ _ _} t j u a b => ?_⟩
  have pe := lt_of_lt_of_le (t.band 0 ⟨le_rfl,r.pt.le⟩).width j
  rw [add_mul]
  apply from_positive r pos _ (s t r.pt.le pe u a.kind b Z).1
  apply m _ pe u i pos t (j.trans u)
  rcases a.kind with rfl|rfl
  · exact Or.inl b
  exact Or.inr b

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
