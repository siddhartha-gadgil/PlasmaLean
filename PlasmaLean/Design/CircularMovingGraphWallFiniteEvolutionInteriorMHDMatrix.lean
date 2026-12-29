/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDMetric

/-! # Symmetric form of the seven Eulerian evolution equations -/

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

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

def sound (μ p γ : ℝ) (a i : Fin 3) (z : State) :=
  if a = i then -(acoustic μ p γ z * clip z) else 0

/-- The transpose blocks encode magnetic tension, magnetic pressure
and induction. -/
def magnetic (a i j : Fin 3) (z : State) :=
  (if i = j then z (mag a) else 0) - (if a = i then z (mag j) else 0)

def crossTerm (μ p γ : ℝ) (a : Fin 3) : Index → Index → State → ℝ
  | .inl _, .inr (.inl i), z => sound μ p γ a i z
  | .inr (.inl i), .inl _, z => sound μ p γ a i z
  | .inr (.inl i), .inr (.inr j), z => magnetic a i j z
  | .inr (.inr j), .inr (.inl i), z => magnetic a i j z
  | _, _, _ => 0

/-- χ is a fixed smooth spatial cutoff, identically one on the
region of interest. The advective term has already been moved to
the right of the time derivative. -/
def matrix (μ p ρ γ : ℝ) (χ : Space → ℝ) : Coeff Index :=
  fun a i j x z => χ x *
    (crossTerm μ p γ a i j z / metric μ p ρ γ i z -
      if i = j then z (vel a) else 0)

theorem cross_symm (μ p γ : ℝ) (a : Fin 3) (i j : Index) (z : State) :
    crossTerm μ p γ a i j z = crossTerm μ p γ a j i z := by
  rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;> rfl

theorem cross_regular (μ p γ : ℝ) (a : Fin 3) (i j : Index) :
    ContDiff ℝ ∞ (crossTerm μ p γ a i j) := by
  have l (i : Fin 3) : ContDiff ℝ ∞ (sound μ p γ a i) := by
    unfold sound
    split
    · exact ((acoustic_smooth μ p γ).mul clip_smooth).neg
    exact contDiff_const
  have m (i j : Fin 3) : ContDiff ℝ ∞ (magnetic a i j) := by
    unfold magnetic
    refine ContDiff.sub ?_ ?_ <;> split
    · exact entry_smooth _
    · exact contDiff_const
    · exact entry_smooth _
    exact contDiff_const
  rcases i with _ | _ | _ <;> rcases j with _ | _ | _ <;>
    first | exact l _ | exact m _ _ | exact contDiff_const

variable (gas : Gas μ p ρ γ)
include gas

theorem matrix_regular (c : ContDiff ℝ ∞ χ) (a : Fin 3) (i j : Index) :
    ContDiff ℝ ∞ (Function.uncurry (matrix μ p ρ γ χ a i j)) := by
  have d : ContDiff ℝ ∞ (fun z : State => if i = j then z (vel a) else 0) := by
    split
    · exact entry_smooth _
    exact contDiff_const
  have r := ((cross_regular μ p γ a i j).div (metric_smooth μ p ρ γ i)
    fun z => (metric_pos gas i z).ne').sub d
  exact (c.comp contDiff_fst).mul (r.comp contDiff_snd)

theorem matrix_symm (c : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ) :
    Symmetric (matrix μ p ρ γ χ) (metric μ p ρ γ) := by
  refine ⟨⟨matrix_regular gas c,tsupport χ,k.isCompact,?_⟩,metric_smooth μ p ρ γ,
    lower_metric gas,?_⟩
  · intro a i j x hx z
    rw [matrix,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  intro a i j x z
  by_cases b : i = j
  · rw [b]
  simp only [matrix,ite_eq_right b,ite_eq_right (Ne.symm b),sub_zero,cross_symm μ p γ a i j z]
  have r := (metric_pos gas i z).ne'
  have s := (metric_pos gas j z).ne'
  field_simp

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
