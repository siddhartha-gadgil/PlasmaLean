/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnSlab
public import PlasmaLean.Design.CircularMovingGraphRelColumnMomentum
public import PlasmaLean.Design.CircularMovingGraphRelLaunchTori
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundState

/-! # Two-sided neutral phase data on a finite planar column -/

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

variable {q : Fin 6 → ℝ} {M P R Z T b : ℝ} {n : Space} {x₀ : Total}

def band (n : Space) (R Z : ℝ) := closedBall (0:Space) R ∩ {x | |⟪x,n⟫| ≤ Z}

def init (l r : Seed q) (n : Space) (R Z : ℝ) :=
  Seed.piece l r (band n R Z ∩ {x | ⟪x,n⟫ < 0}) (band n R Z)

/-- The two sides share one phase ceiling and one momentum cutoff. -/
def Fits (l : Seed q) (M P : ℝ) :=
  ∀ y, l.val y ≤ M ∧ (y.2 ∉ closedBall 0 P → l.val y = 0)

theorem launch {l r : Seed q} (h : Fits l M P) (j : Fits r M P)
    (a : 0 ≤ M) (n : Space) (R Z : ℝ) :
    ∃ w : Total, Start q M P R w ∧ ⇑w =ᵐ[ν] init l r n R Z := by
  have c : Continuous (fun x : Space => ⟪x,n⟫) := by fun_prop
  have d : MeasurableSet (band n R Z) :=
    measurableSet_closedBall.inter (measurableSet_le c.abs.measurable measurable_const)
  obtain ⟨w,e,t,hq,_⟩ := Seed.launch l r _ _ (d.inter (measurableSet_lt c.measurable
    measurable_const)) d inter_subset_left (isBounded_closedBall.subset inter_subset_left)
  refine ⟨w,⟨?_,t,?_,?_,hq⟩,e⟩
  · filter_upwards [e] with z eq
    rw [eq, Seed.piece]
    split
    · exact ⟨l.nonneg _, (h _).1⟩
    split
    · exact ⟨r.nonneg _, (j _).1⟩
    exact ⟨le_rfl,a⟩
  · filter_upwards [e] with z eq out
    exact eq.trans (Seed.eq_vacant _ _ _ _ _ (fun i : z.1 ∈ band n R Z => out i.1) inter_subset_left _)
  · filter_upwards [e] with z eq out
    rw [eq,Seed.piece]
    split
    · exact (h _).2 out
    split
    · exact (j _).2 out
    rfl

theorem init_out {l r : Seed q} (e : ⇑x₀ =ᵐ[ν] init l r n R Z) :
    ∀ᵐ z ∂ν, z.1 ∉ band n R Z → x₀ z = 0 := by
  filter_upwards [e] with z eq out
  exact eq.trans (Seed.eq_vacant _ _ _ _ _ out inter_subset_left _)

theorem init_shift {l r : Seed q} (e : ⇑x₀ =ᵐ[ν] init l r n R Z)
    (y : Space) (d : ⟪y,n⟫ = 0) (h : b + ‖y‖ ≤ R) :
    ∀ᵐ z ∂ν, z.1 ∈ closedBall 0 b → x₀ (z.1+y,z.2) = x₀ z := by
  filter_upwards [e,(mp y).quasiMeasurePreserving.ae_eq_comp e] with z a b' hz
  have l₀ : z.1 ∈ closedBall (0:Space) R :=
    closedBall_subset_closedBall ((le_add_of_nonneg_right (norm_nonneg _)).trans h) hz
  have l₁ : z.1+y ∈ closedBall (0:Space) R :=
    mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
      ((add_le_add_left (mem_closedBall_zero_iff.mp hz) _).trans h))
  refine b'.trans (Eq.trans ?_ a.symm)
  simp [init,Seed.piece,shift,band,l₀,l₁,inner_add_left,d]

def noField : Flight.Field where
  val _ _ := 0
  cont := continuous_const
  diff _ := differentiable_const _
  joint := by simp; fun_prop
  bound := 0
  nonneg := le_rfl
  size _ _ := norm_zero.le
  deriv _ _ := by simp

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
