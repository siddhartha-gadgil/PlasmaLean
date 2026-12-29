/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionNoExit

/-! # Energy seen by finitely many interface modes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Spectrum

variable {f g : Label} {ε δ : ℝ} {S : Finset FaceMode}

def mass (f : Label) (k : FaceMode) := Frequency.R k 0 ^ 7 * ‖loadCoeff f k‖

def inside (S : Finset FaceMode) (f : Label) := ∑ k ∈ S, mass f k

def outside (S : Finset FaceMode) (f : Label) :=
  ∑' k : ((S : Set FaceMode)ᶜ : Set FaceMode), mass f k

theorem split (c : FiniteLift.Regular f) (S : Finset FaceMode) :
    inside S f + outside S f = FiniteLift.size 7 f :=
  c.high.sum_add_tsum_compl

def price (S : Finset FaceMode) := ∑ k ∈ S, (Frequency.R k 0 ^ 7) ^ 2

theorem nonneg (S : Finset FaceMode) : 0 ≤ price S :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem retained (c : Continuous f) (S : Finset FaceMode) :
    inside S f ^ 2 ≤ price S * Load.traceMass f := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq S (fun k => Frequency.R k 0 ^ 7)
    (fun k => ‖loadCoeff f k‖)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (nonneg S)
  exact (Load.trace_sum c).summable.sum_le_tsum S (fun _ _ => sq_nonneg _) |>.trans_eq
    (Load.trace_sum c).tsum_eq

theorem finite_bound (i o : CurvedFace) :
    ∃ B ≥ (0:ℝ), ∀ {f g : Label}, Continuous f → Continuous g → ∀ S,
      (inside S f + inside S g)^2 ≤
        B * price S * ((weightedRow i f f + weightedRow o g g)/2) := by
  obtain ⟨L,l,a⟩ := FiniteLift.mass_row i
  obtain ⟨M,h,b⟩ := FiniteLift.mass_row o
  refine ⟨4*(L+M),by positivity,?_⟩
  intro f g cf cg S
  have p := nonneg S
  have x := (retained cf S).trans (mul_le_mul_of_nonneg_left (a f cf) p)
  have y := (retained cg S).trans (mul_le_mul_of_nonneg_left (b g cg) p)
  have z := mul_nonneg (mul_nonneg p l) (weightedRow_nonneg o g)
  have r := mul_nonneg (mul_nonneg p h) (weightedRow_nonneg i f)
  linarith only [x,y,z,r,sq_nonneg (inside S f-inside S g)]

end Spectrum

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
