/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilySpeed

/-! # A common propagation speed on an entire bounded family -/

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

variable {C : ℝ}

/-- The lower order growth allowance may depend on the individual
solution. The speed is chosen uniformly from the principal symbols. -/
theorem uniform_cone (h : Symmetric A ν) (k : IsCompact K) (p : 0 < C) :
    ∃ c ≥ (0:ℝ), ∀ {T τ : ℝ} {f : Profile ι} {w : ℝ → Profile ι}
      {v : ℝ × Space → ι → ℝ}, τ < T → Solves A f T w → UniformJets w T C →
      (∀ z ∈ Icc 0 τ ×ˢ K, ContDiffAt ℝ 2 v z) →
      (∀ z ∈ Icc 0 τ ×ˢ K, At A v z) →
      ∀ {y : Space} {R : ℝ}, closedBall y R ⊆ K →
        (∀ x ∈ closedBall y R, f x = v (0,x)) →
        ∀ t ∈ Icc 0 τ, ∀ x : Space, ‖x-y‖ + c*t < R → w t x = v (t,x) := by
  classical
  obtain ⟨c,d,m⟩ := speed h k C
  refine ⟨c,d,?_⟩
  intro T τ f w v pt s u b g
  let W := Function.uncurry w
  have ht (z) (hz : z ∈ Icc 0 τ ×ˢ K) : |z.1| < T := by
    rw [abs_of_nonneg hz.1.1]
    exact hz.1.2.trans_lt pt
  have l (z) (hz : z ∈ Icc 0 τ ×ˢ K) : ‖W z‖ ≤ C := by
    apply (pi_norm_le_iff_of_nonneg p.le).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact u.bound _ (ht _ hz) i [] (by simp) _
  obtain ⟨δ,L,r⟩ := relative (u := W) h (isCompact_Icc.prod k)
    (fun z hz => s.smooth _ (ht z hz) _) b (fun z hz => actual s (ht z hz) _) g
  obtain ⟨D,e⟩ := r.estimate k
  have a : Estimate K (energy (freeze A ν W) (W-v)) (flux (freeze A ν W) (W-v)) τ c D :=
    ⟨d,e.smooth,e.flux,e.nonneg,fun t jt x hx => m _ (t,x) hx (l _ ⟨jt,hx⟩) _,e.growth⟩
  intro y R sub zero t jt x hx
  have i : x ∈ K := by
    apply sub
    rw [mem_closedBall,dist_eq_norm]
    exact (le_add_of_nonneg_right (mul_nonneg d jt.1)).trans hx.le
  have q : EqOn (energy (freeze A ν W) (W-v) 0) 0 (closedBall y R) := by
    intro z hz
    have j : (W-v) (0,z) = 0 :=
      sub_eq_zero.mpr ((congrFun s.initial z).trans (zero _ hz))
    simp [energy,j]
  have j := a.propagate sub q jt hx
  apply sub_eq_zero.mp
  by_contra ne
  exact ((mul_pos r.positive (sq_pos_of_pos (norm_pos_iff.mpr ne))).trans_le
    (r.lower (t,x) ⟨jt,i⟩)).ne' j

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
