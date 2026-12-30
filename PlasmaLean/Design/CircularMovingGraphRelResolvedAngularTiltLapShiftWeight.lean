/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltImpulseFamily

/-! # Joint continuity of the differentiated angular ray test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt


open RelJump

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {b : Kernel} {K : Space → ℝ} {t ξ s : ℝ}

namespace Triangle

theorem Regular_derivative (a : Regular b) (i : Fin 6) :
    Continuous (fun z : ℝ × Space × Space => deriv (fun s => b s i z.2.1 z.2.2) z.1) := by
  let g := fun x : ℝ × Space × Space => b x.1 i x.2.1 x.2.2
  have d (z : ℝ × Space × Space) : deriv (fun s => b s i z.2.1 z.2.2) z.1 =
      fderiv ℝ g z (1,0) := by
    have h := ((a i).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
    exact h.deriv
  simp_rw [d]
  exact ((a i).continuous_fderiv (by simp)).clm_apply continuous_const

def pull (m : Fin 6 → ℝ) (b : Kernel) (K : Space → ℝ) (t ξ : ℝ) (w : Ray) :=
  rayTest K (t-ξ) w (flux m b ξ w)

def debit (m : Fin 6 → ℝ) (b : Kernel) (K : Space → ℝ) (t ξ : ℝ) (w : Ray) :=
  light K (t-ξ) w 0 (directed m b ξ) + change m b K t ξ w

theorem joint_debit (P : ∀ i, 0 < m i) (a : Regular b) (c : ContDiff ℝ 1 K)
    (t : ℝ) (i : Fin 6) :
    Continuous (fun z : (ℝ × Ray) × ℝ × Point => debit m b K t z.1.1 z.1.2 i z.2) := by
  have w : Continuous (fun z : (ℝ × Ray) × ℝ × Point => (z.1.2:Space)) :=
    continuous_subtypeVal.comp continuous_fst.snd
  have d : Continuous (fun z : (ℝ × Ray) × ℝ × Point => t - z.1.1 - z.2.1) :=
    (continuous_const.sub continuous_fst.fst).sub continuous_snd.fst
  have x := continuous_snd.snd.fst.sub (d.smul w)
  have g := w.prodMk continuous_snd.snd.snd
  have y := continuous_fst.fst.prodMk g
  have u := (factor_smooth P i).continuous.comp g
  have e := (a i).continuous.comp y
  have v := (Regular_derivative a i).comp y
  exact ((c.continuous.comp x |>.mul continuous_const).add
    (d.mul (((c.continuous_fderiv one_ne_zero).comp x).clm_apply
      (e.smul (u.smul w))))).add
    (((c.continuous.comp x).mul u).mul ((d.mul v).sub e))

end Triangle

end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
