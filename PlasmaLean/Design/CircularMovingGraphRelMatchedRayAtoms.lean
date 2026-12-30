/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayPatch

/-! # Fixed forcing profiles for the transfer of moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank


variable {ψ φ : Space → ℝ} {U : Set Space}

/-- A smooth unit point load, with the same affine moments as a
concentrated vector F at y. The location y need not be in the domain. -/
def atom (ψ : Space → ℝ) (y F b : Space) := (-scalar ψ y b) • F

theorem atom_support (ψ : Space → ℝ) (y F : Space) :
    tsupport (atom ψ y F) ⊆ tsupport ψ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro b hb
  by_contra n
  exact hb (by simp [atom,off_scalar y n])

theorem atom_load (a : Anchor ψ) (y F : Space) : Load (atom ψ y F) :=
  ⟨(smooth_scalar a.smooth y).neg.smul contDiff_const,
    a.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (atom_support ψ y F)⟩

theorem atom_integral (a : Anchor ψ) (y F : Space) :
    ∫ b, atom ψ y F b = F := by
  unfold atom
  rw [integral_smul_const,integral_neg,scalar_integral a,neg_neg,one_smul]

theorem atom_moment (a : Anchor ψ) (y F v : Space) :
    moment (atom ψ y F) v = ⟪F,v⟫ • y := by
  have e (b : Space) : ⟪atom ψ y F b,v⟫ • b = ⟪F,v⟫ • ((-scalar ψ y b) • b) := by
    rw [atom,real_inner_smul_left,smul_smul,mul_comm]
  unfold moment
  simp_rw [e]
  rw [integral_smul,scalar_moment a]

def exchange (ψ φ : Space → ℝ) (y F b : Space) := atom ψ y F b - atom φ y F b

theorem atom_exchange (o : IsOpen U) (k : IsConnected U)
    (a : Anchor ψ) (b : Anchor φ) (s : tsupport ψ ⊆ U) (t : tsupport φ ⊆ U)
    (y F : Space) : Resolves U (exchange ψ φ y F) :=
  solve_open o k (balanced_difference (atom_load a y F) (atom_load b y F)
    ((atom_integral a y F).trans (atom_integral b y F).symm)
    (fun v => (atom_moment a y F v).trans (atom_moment b y F v).symm))
    ((tsupport_sub _ _).trans (union_subset ((atom_support ..).trans s)
      ((atom_support ..).trans t)))

abbrev Vertex := Option (Fin 3)

def site : Vertex → Space
  | none => 0
  | some i => coordVec i

def barycentric (y : Space) : Vertex → ℝ
  | none => 1 - ∑ i, y i
  | some i => y i

theorem expand (v : Space) : (∑ i, v i • coordVec i) = v := by
  ext i
  fin_cases i <;> simp [coordVec,Fin.sum_univ_succ]

theorem affine_unit (y : Space) : ∑ j, barycentric y j = 1 := by
  simp [Fintype.sum_option,barycentric]

theorem affine_point (y : Space) : ∑ j, barycentric y j • site j = y := by
  simp [Fintype.sum_option,site,barycentric,expand]

theorem affine_scalar (ψ : Space → ℝ) (b y : Space) :
    ∑ j, barycentric y j * (-scalar ψ (site j) b) = -scalar ψ y b := by
  let D := fderiv ℝ ψ b
  have e (j : Vertex) : barycentric y j * (-scalar ψ (site j) b) =
      barycentric y j * (D b + 4 * ψ b) - D (barycentric y j • site j) := by
    rw [scalar,map_sub,map_smul,smul_eq_mul]
    unfold D
    ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← map_sum,affine_point,affine_unit,
    scalar,map_sub]
  unfold D
  ring

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
