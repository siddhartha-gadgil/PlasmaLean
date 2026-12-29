/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftUniformCauchy

/-! # Uniform lifetime and spatial convergence for the translating layer -/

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

namespace Drift

open Hyperbolic Interior

variable {φ : Space → ℝ} {Ω K S : Set Space} {B : Space → Space} {μ p ρ γ : ℝ}
    {c x : Space} {t T τ : ℝ} {u : ℝ → Profile MHD.Index} {χ : Space → ℝ}

variable {L C : ℝ} {Z : Space → ℝ → Profile MHD.Index}

theorem speed_bound (j : UniformJets u T C) (p : 0 < C) (ht : |t| < T) (x : Space) :
    ‖MHD.U u t x‖ ≤ 3*C := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _ : Fin 3, C^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs]
      exact j.bound _ ht (MHD.vel i) [] (by simp) x
    _ ≤ (3*C)^2 := by simp; nlinarith [sq_nonneg C]

/-- Simultaneous uniform convergence of density perturbation, velocity,
and magnetic field on the entire band. Spatial derivatives are ordered
coordinate words of length at most four. -/
def EquilibriumLimit (φ : Space → ℝ) (B : Space → Space)
    (Z : Space → ℝ → Profile MHD.Index) (τ : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ c : Space, ‖c‖ < δ →
    ∀ i, ∀ w ∈ words 4, ∀ t ∈ Icc (-τ) τ, ∀ x ∈ band φ (1/8) (7/8),
      |Limit.jet (Z c t) i w x - Limit.jet (MHD.quiet B t) i w x| < ε

theorem limit_of_static (h : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ)
    (d : ContinuousJets Z T) (m : τ < T)
    (y : ∀ t ∈ Icc (-τ) τ, EqOn (Z 0 t) (MHD.quiet B t) (band φ (1/8) (7/8))) :
    EquilibriumLimit φ B Z τ := by
  intro ε e
  have k : IsCompact (buffer φ) := band_compact h ks (by norm_num) _
  have p (z) (hz : z ∈ Icc (-τ) τ ×ˢ buffer φ) : |z.1| < T :=
    (abs_le.mpr hz.1).trans_lt m
  obtain ⟨δ,pδ,q⟩ := Metric.mem_nhds_iff.mp
    (MHD.compact_jet d 0 (isCompact_Icc.prod k) p e)
  refine ⟨δ,pδ,?_⟩
  intro c hc i w hw t ht x hx
  rw [← MHD.jet_equal ((y t ht).eventuallyEq_of_mem ((band_open h _ _).mem_nhds hx))]
  exact q (mem_ball_zero_iff.mpr hc) i w hw (t,x) ⟨ht,in_buffer hx⟩

/-- The duration and the speed bound are independent of the chosen
translation in a prescribed ball. All material parameters and the
background field are fixed. -/
theorem uniform_layer (L : ℝ) (pL : 0 < L) (gas : MHD.Gas μ p ρ γ)
    (hφ : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ) (o : IsOpen Ω) (s : Side Ω B)
    (inc : {x | φ x ∈ Icc (1/10) (9/10)} ⊆ Ω) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), ∃ Z : Space → ℝ → Profile MHD.Index,
      (∀ c ∈ closedBall (0:Space) L,
        Layer φ c (Icc (-T) T) B μ p ρ γ (MHD.N (Z c)) (MHD.U (Z c)) (MHD.G (Z c)) ∧
        (∀ x ∈ band φ (1/8) (7/8), ‖MHD.U (Z c) 0 x‖ ≤ ‖c‖) ∧
        (∀ x ∈ band φ (1/8) (7/8), MHD.U (Z c) 0 x = Real.smoothTransition (3*φ x-1) • c) ∧
        (∀ t ∈ Icc (-T) T, ∀ x ∈ band φ (1/8) (7/8), ‖MHD.U (Z c) t x‖ ≤ C)) ∧
      EquilibriumLimit φ B Z T := by
  have k : IsCompact (buffer φ) := band_compact hφ ks (by norm_num) _
  obtain ⟨χ,a,b,m,j⟩ := cutoff_exists k o inc
  have e (x) (hx : x ∈ buffer φ) : χ x = 1 := (j x hx).eq_of_nhds
  obtain ⟨T,pt,C,pc,Z,d,f⟩ := cauchy_family pL gas a b hφ o s m
  obtain ⟨τ,g,v⟩ := uniform_edges gas a b hφ ks e o s inc pL pt pc
  refine ⟨τ,g.1,3*C,by positivity,Z,?_,?_⟩
  · intro c hc
    have u := mem_closedBall_zero_iff.mp hc
    obtain ⟨sol,w⟩ := f c u
    obtain ⟨r,z⟩ := recover_layer gas hφ ks e o s inc sol g (v u sol w).1
    refine ⟨r,?_,fun _ hx => z hx,fun _ ht x _ =>
      speed_bound w pc ((abs_le.mpr ht).trans_lt g.2) x⟩
    intro x hx
    rw [z hx]
    exact ramp_norm _ _ _
  have p₀ : ‖(0:Space)‖ ≤ L := by simpa using pL.le
  obtain ⟨q,r⟩ := f _ p₀
  exact limit_of_static hφ ks d g.2 ((v p₀ q r).2 rfl)

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
