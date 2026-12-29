/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorDriftUniformEnergy

/-! # Continuous choice of Cauchy solutions for bounded translations -/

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

/-- Saturating the parameter outside the chosen ball gives a
continuous family defined on the whole velocity space. -/
def cap (L : ℝ) (c : Space) := (L / max L ‖c‖) • c

theorem cap_continuous (pL : 0 < L) : Continuous (cap L) := by
  exact (continuous_const.div (continuous_const.max continuous_norm)
    (fun _ => (pL.trans_le (le_max_left _ _)).ne')).smul continuous_id

theorem cap_fixed (pL : 0 < L) (m : ‖c‖ ≤ L) : cap L c = c := by
  rw [cap,max_eq_left m,div_self pL.ne',one_smul]

theorem cap_mem (pL : 0 < L) (c : Space) : cap L c ∈ closedBall (0:Space) L := by
  rw [mem_closedBall_zero_iff]
  rcases le_total ‖c‖ L with m | m
  · rwa [cap_fixed pL m]
  have q := pL.trans_le m
  rw [cap,max_eq_right m,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    div_mul_cancel₀ _ q.ne']

theorem data_continuous (χ φ : Space → ℝ) (B : Space → Space) :
    Continuous (fun c => data χ φ c B) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  rintro (_|i|i)
  · change Continuous (fun _ : Space => χ y * (1-1))
    exact continuous_const
  · change Continuous (fun c : Space => χ y * ((smoothTransition (3*φ y-1) • c) i))
    exact continuous_const.mul ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
      ((continuous_const (y := smoothTransition (3*φ y-1))).smul continuous_id))
  change Continuous (fun _ : Space => χ y * B y i)
  exact continuous_const

theorem cauchy_family (pL : 0 < L) (gas : MHD.Gas μ p ρ γ)
    (a : ContDiff ℝ ∞ χ) (b : HasCompactSupport χ) (h : ContDiff ℝ ∞ φ)
    (o : IsOpen Ω) (s : Side Ω B) (m : tsupport χ ⊆ Ω) :
    ∃ T > (0:ℝ), ∃ C > (0:ℝ), ∃ Z : Space → ℝ → Profile MHD.Index, ContinuousJets Z T ∧
      ∀ c : Space, ‖c‖ ≤ L →
        Solves (MHD.matrix μ p ρ γ χ) (data χ φ c B) T (Z c) ∧ UniformJets (Z c) T C := by
  have k := MHD.matrix_symm gas a b
  obtain ⟨R,d⟩ := (isCompact_closedBall (0 : Space) L).exists_bound_of_continuousOn
    (energy_continuous μ p ρ γ χ φ B).continuousOn
  let F : Space → Sublevel (MHD.metric μ p ρ γ) R :=
    fun c => ⟨data χ φ (cap L c) B,data_smooth h o s a m _,b.smul_right,
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (d _ (cap_mem pL c)))⟩
  have f : Continuous F :=
    ((data_continuous χ φ B).comp (cap_continuous pL)).subtype_mk _
  obtain ⟨T,pt,C,pc,Y,y,j⟩ := k.wellposed R
  refine ⟨T,pt,C,pc,Y ∘ F,?_,?_⟩
  · intro c t ht x i w hw
    exact (j (F c) t ht x i w hw).comp (x := (c,t,x))
      ((f.comp continuous_fst).prodMk continuous_snd).continuousAt
  intro c hc
  have e : (F c).val = data χ φ c B := by
    change data χ φ (cap L c) B = _
    rw [cap_fixed pL hc]
  exact ⟨e ▸ (y (F c)).1,(y (F c)).2⟩

end Drift

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
