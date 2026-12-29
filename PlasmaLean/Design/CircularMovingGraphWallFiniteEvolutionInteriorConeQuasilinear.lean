/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeCompare

/-! # Propagation for a quasilinear system with diagonal symmetrizer -/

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

namespace Interior

namespace Cone

open TauCeti TauCeti.SymmetricHyperbolic

open Matrix Hyperbolic

variable {ι : Type} [Fintype ι]
    {M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ}
    {u : ℝ × Space → ι → ℝ}
    {z : ℝ × Space}

variable {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
    {v : ℝ × Space → ι → ℝ} {S : Set (ℝ × Space)} {K : Set Space}
    {T t : ℝ} {x : Space}

/-- No global domain or support assumption enters this pointwise
equation. -/
def At (A : Coeff ι) (u : ℝ × Space → ι → ℝ) (z : ℝ × Space) : Prop :=
  ∀ i, fderiv ℝ u z (direction none) i =
    ∑ a, ∑ j, A a i j z.2 (u z) * fderiv ℝ u z (direction (some a)) j

variable [DecidableEq ι]

theorem operator_eq (A : Coeff ι) (ν : ι → (ι → ℝ) → ℝ)
    (u v : ℝ × Space → ι → ℝ) (z : ℝ × Space) (i : ι) :
    operator (freeze A ν u) v z i =
      ν i (u z) * fderiv ℝ v z (direction none) i - evaluate A ν (inputs u v u z) i := by
  rw [operator,Fintype.sum_option,Pi.add_apply,Finset.sum_apply,freeze,mulVec_diagonal]
  simp only [freeze,mulVec,dotProduct,of_apply,evaluate,inputs,
    Finset.mul_sum,neg_mul,mul_assoc,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem difference (ν : ι → (ι → ℝ) → ℝ) (a : At A u z) (b : At A v z)
    (c : DifferentiableAt ℝ u z) (d : DifferentiableAt ℝ v z) :
    operator (freeze A ν u) (u-v) z =
      evaluate A ν (inputs u v u z) - evaluate A ν (inputs u v v z) := by
  have r : operator (freeze A ν u) (u-v) z =
      operator (freeze A ν u) u z - operator (freeze A ν u) v z := by
    simp only [operator,fderiv_sub c d,sub_apply,
      mulVec_sub,Finset.sum_sub_distrib]
  rw [r]
  ext i
  rw [Pi.sub_apply,Pi.sub_apply,operator_eq,operator_eq,a i,b i]
  simp only [evaluate,inputs]
  ring

theorem relative (h : Symmetric A ν) (k : IsCompact S)
    (a : ∀ z ∈ S, ContDiffAt ℝ 2 u z) (b : ∀ z ∈ S, ContDiffAt ℝ 2 v z)
    (f : ∀ z ∈ S, At A u z) (g : ∀ z ∈ S, At A v z) :
    ∃ δ L, Relative (freeze A ν u) (u-v) S δ L := by
  obtain ⟨δ,d,hδ⟩ := h.lower
  obtain ⟨L,m⟩ := evaluate_difference h k a b
  refine ⟨δ,L,d,fun z hz => freeze_smooth h (a z hz),
    fun z hz => ((a z hz).sub (b z hz)).of_le (by norm_num),
    fun z _ => freeze_symm h u z,fun z _ => freeze_lower d hδ A u z _,?_⟩
  intro z hz
  rw [difference ν (f _ hz) (g _ hz) ((a _ hz).differentiableAt (by norm_num))
    ((b _ hz).differentiableAt (by norm_num))]
  exact m _ hz

omit [DecidableEq ι] in
/-- A finite propagation speed for two classical solutions on a compact
cylinder. The same speed applies to every initial ball in the cylinder. -/
theorem compare (h : Symmetric A ν) (k : IsCompact K)
    (a : ∀ z ∈ Icc 0 T ×ˢ K, ContDiffAt ℝ 2 u z)
    (b : ∀ z ∈ Icc 0 T ×ˢ K, ContDiffAt ℝ 2 v z)
    (f : ∀ z ∈ Icc 0 T ×ˢ K, At A u z) (g : ∀ z ∈ Icc 0 T ×ˢ K, At A v z) :
    ∃ c ≥ (0:ℝ), ∀ {y : Space} {R : ℝ}, closedBall y R ⊆ K →
      (∀ x ∈ closedBall y R, u (0,x) = v (0,x)) →
      ∀ t ∈ Icc 0 T, ∀ x : Space, ‖x-y‖ + c*t < R → u (t,x) = v (t,x) := by
  classical
  obtain ⟨_,_,r⟩ := relative h (isCompact_Icc.prod k) a b f g
  simpa only [Pi.sub_apply,sub_eq_zero] using r.propagate k

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
