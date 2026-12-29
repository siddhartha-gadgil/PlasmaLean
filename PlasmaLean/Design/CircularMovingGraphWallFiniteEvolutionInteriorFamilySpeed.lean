/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDLaunch

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyFamilyTopology

/-! # Uniform propagation speed from bounds on the state alone -/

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

variable [DecidableEq ι] {A : Coeff ι} {ν : ι → (ι → ℝ) → ℝ}
    {v : ℝ × Space → ι → ℝ} {S : Set (ℝ × Space)} {K : Set Space}
    {T t : ℝ} {x : Space}

/-- The current depends on the point, the state at which the equation
is frozen, and the relative amplitude. -/
def symbol (A : Coeff ι) (ν : ι → (ι → ℝ) → ℝ)
    (p : Space × (ι → ℝ) × (ι → ℝ)) :=
  current (freeze A ν (fun _ => p.2.1)) (0,p.1) p.2.2

theorem symbol_cont (h : Symmetric A ν) : Continuous (symbol A ν) := by
  let q : Space × (ι → ℝ) × (ι → ℝ) → ι → ℝ := fun p => p.2.2
  have e (i : ι) : ContDiff ℝ ∞ (fun p => q p i) :=
    contDiff_pi.mp (show ContDiff ℝ ∞ q by unfold q; fun_prop) i
  have a : ContDiff ℝ ∞ (fun p : Space × (ι → ℝ) × (ι → ℝ) => p.2.1) := by fun_prop
  have b := contDiff_fst.prodMk a
  refine ContDiff.continuous (𝕜 := ℝ) (n := ∞) ?_
  apply (contDiff_piLp 2).mpr
  intro k
  simp only [symbol,current,WithLp.ofLp_toLp,freeze,of_apply,mulVec,dotProduct]
  exact ContDiff.sum fun i _ => (e i).mul (ContDiff.sum fun j _ =>
    ((((h.metric i).comp a).mul ((h.smooth k i j).comp b)).neg).mul (e j))

theorem speed (h : Symmetric A ν) (k : IsCompact K) (D : ℝ) :
    ∃ c ≥ (0:ℝ), ∀ (u : ℝ × Space → ι → ℝ) (z : ℝ × Space), z.2 ∈ K → ‖u z‖ ≤ D →
      ∀ w : ι → ℝ, ‖current (freeze A ν u) z w‖ ≤
        c * (w ⬝ᵥ (freeze A ν u none z *ᵥ w)) := by
  obtain ⟨δ,p,l⟩ := h.lower
  obtain ⟨C,b⟩ := (k.prod ((isCompact_closedBall (0 : ι → ℝ) D).prod
    (isCompact_closedBall (0 : ι → ℝ) 1))).exists_bound_of_continuousOn
      (symbol_cont h).continuousOn
  refine ⟨max C 0 / δ,by positivity,?_⟩
  intro u z hz m w
  have r : ‖w‖⁻¹ • w ∈ closedBall (0 : ι → ℝ) 1 := by
    rw [mem_closedBall_zero_iff]
    by_cases e : w = 0
    · simp [e]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have d : ‖w‖ • ‖w‖⁻¹ • w = w := by
    by_cases e : w = 0
    · simp [e]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr e) w
  have q : current (freeze A ν u) z w =
      ‖w‖^2 • symbol A ν (z.2,u z,‖w‖⁻¹ • w) := by
    have y := congrArg Prod.fst
      (pair_scale (M := freeze A ν u) (z := z) (‖w‖⁻¹ • w) 0 ‖w‖)
    rw [d] at y
    exact y
  rw [q,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm]
  have j := b (z.2,u z,‖w‖⁻¹ • w) ⟨hz,mem_closedBall_zero_iff.mpr m,r⟩
  have n := mul_le_mul_of_nonneg_right (j.trans (le_max_left _ 0)) (sq_nonneg ‖w‖)
  refine n.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_assoc,mul_comm _ δ]
  exact mul_le_mul_of_nonneg_left (freeze_lower p l A u z w) (by positivity)

end Cone

end Interior

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
