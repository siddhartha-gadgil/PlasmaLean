/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionSpectrumTail

/-! # Arbitrarily slow divergent Fourier weights suffice -/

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

variable {weight : FaceMode → ℝ}

def Moment (weight : FaceMode → ℝ) (R : ℝ) (f : Label) :=
  Summable (fun k => weight k * mass f k) ∧ (∑' k, weight k * mass f k) ≤ R

theorem weighted_bound (w : ∀ k, 0 ≤ weight k) {R a : ℝ} (p : Moment weight R f)
    (c : FiniteLift.Regular f) (large : ∀ k ∉ S, a ≤ weight k) : a * outside S f ≤ R := by
  let D := (S : Set FaceMode)ᶜ
  have m : Summable (fun k : D => mass f k) := c.high.subtype _
  have n : Summable (fun k : D => weight k * mass f k) := p.1.subtype _
  unfold outside
  rw [← tsum_mul_left]
  apply le_trans ((m.mul_left a).tsum_le_tsum
    (fun k : D => mul_le_mul_of_nonneg_right (large k.val k.property)
      (FiniteLift.summand_nonneg 7 f k.val)) n)
  exact (Summable.tsum_subtype_le _ D (fun k =>
    mul_nonneg (w k) (FiniteLift.summand_nonneg 7 f k)) p.1).trans p.2

def BoundedBy (weight : FaceMode → ℝ) (R : ℝ) (f g : Label) :=
  Moment weight R f ∧ Moment weight R g

theorem tight (w : ∀ k, 0 ≤ weight k) (lim : Tendsto weight cofinite atTop) (R : ℝ) :
    Tight (BoundedBy weight R) := by
  intro r pr
  let a := (2*|R|+1)/r
  have pa : 0 < a := by unfold a; positivity
  have ev := eventually_cofinite.mp (lim.eventually (eventually_ge_atTop a))
  classical
  let S := ev.toFinset
  have hi : ∀ k ∉ S, a ≤ weight k :=
    fun k hk => by_contra fun l => hk (ev.mem_toFinset.mpr l)
  refine ⟨S,?_⟩
  intro f g cf cg h
  have x := weighted_bound w h.1 cf hi
  have y := weighted_bound w h.2 cg hi
  apply le_of_mul_le_mul_left _ pa
  have e : a*r = 2*|R|+1 := div_mul_cancel₀ _ pr.ne'
  linarith only [e,x,y,le_abs_self R]

include u in
theorem weighted_no_exit (pm : 0 ≤ μ) (pp : 0 ≤ p) (pq : 0 ≤ q) :
    ∃ δ > (0:ℝ), ∀ ε ∈ Ioc (0:ℝ) δ,
    ∀ weight : FaceMode → ℝ, (∀ k, 0 ≤ weight k) → Tendsto weight cofinite atTop →
    ∀ R : ℝ, Protected v H W μ p q i o Ψ ε (BoundedBy weight R) := by
  obtain ⟨δ,k,B,pb,e⟩ := low_modes u pm pp pq
  exact ⟨δ,k,fun _ pe _ w lim R => e.tight pb pe (tight w lim R)⟩

end Spectrum

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
