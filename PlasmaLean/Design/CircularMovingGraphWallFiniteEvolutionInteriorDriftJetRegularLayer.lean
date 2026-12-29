/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftJetSmooth

/-! # A uniformly smooth choice of the Cauchy layer -/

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

theorem uniform_layer_four (L : ℝ) (pL : 0 < L) (gas : MHD.Gas μ p ρ γ)
    (hφ : ContDiff ℝ ∞ φ) (ks : HasCompactSupport φ) (o : IsOpen Ω) (s : Side Ω B)
    (inc : {x | φ x ∈ Icc (1/10) (9/10)} ⊆ Ω) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), ∃ Z : Space → ℝ → Profile MHD.Index,
      (∀ c ∈ closedBall (0:Space) L,
        Layer φ c (Icc (-T) T) B μ p ρ γ (MHD.N (Z c)) (MHD.U (Z c)) (MHD.G (Z c)) ∧
        (∀ x ∈ band φ (1/8) (7/8), ‖MHD.U (Z c) 0 x‖ ≤ ‖c‖) ∧
        (∀ x ∈ band φ (1/8) (7/8), MHD.U (Z c) 0 x = Real.smoothTransition (3*φ x-1) • c) ∧
        (∀ t ∈ Icc (-T) T, ∀ x ∈ band φ (1/8) (7/8), ‖MHD.U (Z c) t x‖ ≤ C)) ∧
      EquilibriumLimit φ B Z T ∧ (∀ c, ∀ t ∈ Icc (-T) T, ContDiff ℝ 4 (Z c t)) := by
  have k : IsCompact (buffer φ) := band_compact hφ ks (by norm_num) _
  obtain ⟨χ,a,b,m,j⟩ := cutoff_exists k o inc
  have e (x) (hx : x ∈ buffer φ) : χ x = 1 := (j x hx).eq_of_nhds

  obtain ⟨R,d⟩ := (isCompact_closedBall (0 : Space) L).exists_bound_of_continuousOn
    (energy_continuous μ p ρ γ χ φ B).continuousOn
  let F : Space → Sublevel (MHD.metric μ p ρ γ) R :=
    fun c => ⟨data χ φ (cap L c) B,data_smooth hφ o s a m _,b.smul_right,
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (d _ (cap_mem pL c)))⟩
  have f : Continuous F :=
    ((data_continuous χ φ B).comp (cap_continuous pL)).subtype_mk _
  obtain ⟨T,pt,C,pc,Y,y,g,reg⟩ := wellposed_four (MHD.matrix_symm gas a b) R
  let Z := Y ∘ F
  have cont : ContinuousJets Z T := by
    intro c t ht x i w hw
    exact (g (F c) t ht x i w hw).comp (x := (c,t,x))
        ((f.comp continuous_fst).prodMk continuous_snd).continuousAt
  have solver (c : Space) (hc : ‖c‖ ≤ L) :
      Solves (MHD.matrix μ p ρ γ χ) (data χ φ c B) T (Z c) ∧ UniformJets (Z c) T C := by
    have h : (F c).val = data χ φ c B := by
      change data χ φ (cap L c) B = _
      rw [cap_fixed pL hc]
    exact ⟨h ▸ (y (F c)).1,(y (F c)).2⟩
  obtain ⟨τ,r,v⟩ := uniform_edges gas a b hφ ks e o s inc pL pt pc
  refine ⟨τ,r.1,3*C,by positivity,Z,?_,?_,fun c _ ht =>
    reg (F c) _ ((abs_le.mpr ht).trans_lt r.2)⟩
  · intro c hc
    have u := mem_closedBall_zero_iff.mp hc
    obtain ⟨sol,w⟩ := solver c u
    obtain ⟨h,z⟩ := recover_layer gas hφ ks e o s inc sol r (v u sol w).1
    refine ⟨h,?_,fun _ hx => z hx,fun _ ht x _ =>
      speed_bound w pc ((abs_le.mpr ht).trans_lt r.2) x⟩
    intro x hx
    rw [z hx]
    exact ramp_norm _ _ _
  have p₀ : ‖(0:Space)‖ ≤ L := by simpa using pL.le
  obtain ⟨n,z⟩ := solver _ p₀
  exact limit_of_static hφ ks cont r.2 ((v p₀ n z).2 rfl)

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
