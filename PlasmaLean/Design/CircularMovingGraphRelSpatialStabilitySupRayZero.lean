/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupFootprint

/-! # No optical drive from a spatially homogeneous radial cell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Mild.Pulse Pulse.Retarded MaxwellGroup.Kirchhoff
open Average (V V_smooth)

namespace Stability

namespace Supremum


variable {x₀ : Total} {T ρ P M N R J δ l B : ℝ}
    {G : ℝ → Cell → Cell} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {D H : Flight.Field} {a : Mild.Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {χ : Pulse.Weight} {Y : Pulse.Exterior.Profile} {V₀ : ℝ → Cell}
    {b : Space} {t : ℝ} {f g : ℝ → Total}

variable {A L I E K W U C : ℝ}

variable {F : Symbol} {c : Retarded.Profile} {κ : Space → ℝ}


theorem derivative_zero (ck : ContDiff ℝ 1 κ) (hk : HasCompactSupport κ) (v : Space) :
    Integrable (fun x => fderiv ℝ κ x v) ∧ (∫ x, fderiv ℝ κ x v) = 0 := by
  have c : Continuous (fun x => fderiv ℝ κ x v) :=
    (ck.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have s := (hk.fderiv ℝ).comp_left (g:=fun F => F v) (by simp)
  have i := c.integrable_of_hasCompactSupport s (μ:=volume)
  have l := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ:=volume) (f:=fun _ : Space => (1:ℝ)) (g:=κ) (v:=v)
    (by simp) (by simpa using i)
    (by simpa using ck.continuous.integrable_of_hasCompactSupport hk (μ:=volume))
    (fun _ _ => differentiableAt_const _)
    (fun _ _ => ck.differentiable one_ne_zero _)
  exact ⟨i,by simpa using l⟩

theorem Window.light_slice (u : Window b J Y χ) (i : Inside b J t κ)
    (ck : ContDiff ℝ 1 κ) (hk : HasCompactSupport κ)
    {s : ℝ} (hs : s ∈ Icc 0 t) (w : Ray) (p : Species.Momentum) :
    (∫ x : Space, eval χ s (x,p) * eval (Retarded.light κ t w c F) s (x,p)) =
      Pulse.Exterior.value Y s p * ((∫ x, κ x) * c p.1 p.2) := by
  have e (x : Space) :
      eval χ s (x,p) * eval (Retarded.light κ t w c F) s (x,p) =
      Pulse.Exterior.value Y s p * eval (Retarded.light κ t w c F) s (x,p) := by
    by_cases j : x ∈ ball b (J-s)
    · exact congrArg (· * eval (Retarded.light κ t w c F) s (x,p))
        ((u.agrees s x (ball_subset_ball (sub_le_self _ hs.1) j) p.1 p.2).eq_of_nhds)
    rw [i.light_zero hs w (x,p) j,mul_zero,mul_zero]
  simp_rw [e,integral_const_mul]
  congr 1
  let d := F p.1 w p.2
  let g := fun x => κ x * c p.1 p.2 + (t-s) * fderiv ℝ κ x d
  change (∫ x : Space, g (x-(t-s) • (w:Space))) = _
  rw [integral_sub_right_eq_self]
  have m₀ := ck.continuous.integrable_of_hasCompactSupport hk (μ:=volume)
  obtain ⟨j,l⟩ := derivative_zero ck hk d
  unfold g
  rw [integral_add (m₀.mul_const _) (j.const_mul _),integral_mul_const,integral_const_mul,
    l,mul_zero,add_zero]

theorem charge_odd (m q : Fin 6 → ℝ) (e : Space) :
    ∀ i p, Retarded.charge m q e i (-p) = -Retarded.charge m q e i p := by
  intro i p
  have k : Average.V (m i) (-p) = -Average.V (m i) p := by simp [Average.V,Rel.Collision.H]
  simp [Retarded.charge,k]

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
