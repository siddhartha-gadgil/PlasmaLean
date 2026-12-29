/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorConeQuasilinear

/-! # Local uniqueness for the evolutionary Cauchy problem -/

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

theorem slice_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × Space → E} (h : DifferentiableAt ℝ g (t,x)) (a : Fin 3) :
    fderiv ℝ (fun y => g (t,y)) x (coordVec a) =
      fderiv ℝ g (t,x) (direction (some a)) := by
  have b := h.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ (g ∘ fun y => (t,y)) _ _ = _
  rw [b.fderiv]
  rfl

theorem actual {f : Profile ι} {w : ℝ → Profile ι}
    (s : Solves A f T w) (ht : |t| < T) (x : Space) :
    At A (Function.uncurry w) (t,x) := by
  have h := (s.smooth t ht x).differentiableAt (by norm_num)
  let u := Function.uncurry w
  intro i
  have d : deriv (fun r => w r x i) t = fderiv ℝ u (t,x) (direction none) i := by
    have q := (has_dt (E := fun r y => w r y i) (differentiableAt_pi.mp h i)).deriv
    rw [q,dt]
    change fderiv ℝ (fun y => u y i) (t,x) _ = _
    rw [fderiv_apply h]
    rfl
  have m (a : Fin 3) (j : ι) : fderiv ℝ (fun y => w t y j) x (coordVec a) =
      fderiv ℝ u (t,x) (direction (some a)) j := by
    change fderiv ℝ (fun y => u (t,y) j) _ _ = _
    rw [slice_derivative (g := fun y => u y j) (differentiableAt_pi.mp h j) a,
      fderiv_apply h]
    rfl
  have b := s.system t ht x i
  simp only [d,m] at b
  exact b

/-- Compare with a solution given only locally. In particular the
comparison can be a static background in a collar. -/
theorem domain {f : Profile ι} {w : ℝ → Profile ι} {T' : ℝ}
    (h : Symmetric A ν) (s : Solves A f T w) (pt : T' < T) (k : IsCompact K)
    (b : ∀ z ∈ Icc 0 T' ×ˢ K, ContDiffAt ℝ 2 v z)
    (g : ∀ z ∈ Icc 0 T' ×ˢ K, At A v z) :
    ∃ c ≥ (0:ℝ), ∀ {y : Space} {R : ℝ}, closedBall y R ⊆ K →
      (∀ x ∈ closedBall y R, f x = v (0,x)) →
      ∀ t ∈ Icc 0 T', ∀ x : Space, ‖x-y‖ + c*t < R → w t x = v (t,x) := by
  have p (z) (hz : z ∈ Icc 0 T' ×ˢ K) : |z.1| < T := by
    rw [abs_of_nonneg hz.1.1]
    exact hz.1.2.trans_lt pt
  obtain ⟨c,d,r⟩ := compare h k (fun z hz => s.smooth _ (p z hz) _) b
    (fun z hz => actual s (p z hz) _) g
  refine ⟨c,d,?_⟩
  intro y R j m
  exact r j (fun x hx => (congrFun s.initial x).trans (m x hx))

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
