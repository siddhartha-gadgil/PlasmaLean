/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorCone

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyData
public import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-! # The local symmetric energy current -/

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

variable {K : Set Space} {t T c L R ε : ℝ} {a x : Space}
    {E : ℝ → Space → ℝ} {V : ℝ → Space → Space}

open Matrix Hyperbolic

variable {ι : Type} [Fintype ι]
    {M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ}
    {u : ℝ × Space → ι → ℝ}
    {z : ℝ × Space}

/-- Time is indexed by none. A single directional derivative rule
then covers all four components of the energy current. -/
def direction : Option (Fin 3) → ℝ × Space
  | none => (1,0)
  | some i => (0,coordVec i)

def energy (M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ)
    (u : ℝ × Space → ι → ℝ) (t : ℝ) (x : Space) :=
  u (t,x) ⬝ᵥ (M none (t,x) *ᵥ u (t,x))

def current (M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ)
    (z : ℝ × Space) (w : ι → ℝ) : Space :=
  WithLp.toLp 2 fun i => w ⬝ᵥ (M (some i) z *ᵥ w)

def flux (M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ)
    (u : ℝ × Space → ι → ℝ) (t : ℝ) (x : Space) :=
  current M (t,x) (u (t,x))

/-- The symmetric system applied to the field u. -/
def operator (M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ)
    (u : ℝ × Space → ι → ℝ) (z : ℝ × Space) :=
  ∑ a, M a z *ᵥ fderiv ℝ u z (direction a)

def coefficientRate (M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ)
    (z : ℝ × Space) : Matrix ι ι ℝ :=
  ∑ a, of (fun i j => fderiv ℝ (fun y => M a y i j) z (direction a))

def work (M : Option (Fin 3) → ℝ × Space → Matrix ι ι ℝ)
    (z : ℝ × Space) (w r : ι → ℝ) :=
  w ⬝ᵥ (coefficientRate M z *ᵥ w) + 2 * (w ⬝ᵥ r)

variable (h : ∀ a i j, ContDiffAt ℝ 1 (fun y => M a y i j) z)
    (k : ContDiffAt ℝ 1 u z)

include h k in
theorem quadratic (a : Option (Fin 3)) :
    ContDiffAt ℝ 1 (fun y => u y ⬝ᵥ (M a y *ᵥ u y)) z := by
  simp only [mulVec,dotProduct]
  refine ContDiffAt.sum fun i _ => (contDiffAt_pi.mp k i).mul ?_
  exact ContDiffAt.sum fun j _ => (h a i j).mul (contDiffAt_pi.mp k j)

include h k in
theorem flux_regular :
    ContDiffAt ℝ 1 (Function.uncurry (flux M u)) z :=
  (contDiffAt_piLp 2).mpr fun i => quadratic h k (some i)

theorem space_derivative {f : ℝ × Space → Space}
    (h : DifferentiableAt ℝ f (t,x)) (i : Fin 3) :
    fderiv ℝ (fun y => f y i) (t,x) (direction (some i)) =
      fderiv ℝ (fun y => f (t,y)) x (coordVec i) i := by
  have q := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp _ h.hasFDerivAt
  have r := h.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ ((PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin 3 => ℝ) i) ∘ f) _ _ =
      fderiv ℝ (f ∘ fun y => (t,y)) _ _ _
  rw [q.fderiv,r.fderiv]
  rfl

theorem identity (h : ∀ a i j, ContDiffAt ℝ 1 (fun y => M a y i j) (t,x))
    (k : ContDiffAt ℝ 1 u (t,x)) (s : ∀ a, (M a (t,x)).IsSymm) :
    dt (energy M u) t x + fieldDiv (flux M u t) x =
      work M (t,x) (u (t,x)) (operator M u (t,x)) := by
  let Q (a) (y) := u y ⬝ᵥ (M a y *ᵥ u y)
  have e : dt (energy M u) t x + fieldDiv (flux M u t) x =
      ∑ a, fderiv ℝ (Q a) (t,x) (direction a) := by
    rw [Fintype.sum_option,fieldDiv,divOp]
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      (space_derivative ((flux_regular h k).differentiableAt one_ne_zero) i).symm
  rw [e,work,coefficientRate,operator,sum_mulVec,dotProduct_sum,dotProduct_sum,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ =>
    (s a).fderiv_dotProduct_mulVec_self_apply
      (fun i j => (h a i j).differentiableAt one_ne_zero)
      (k.differentiableAt one_ne_zero) (direction a)

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
