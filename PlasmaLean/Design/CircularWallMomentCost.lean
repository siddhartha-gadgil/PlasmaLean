/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPushMoments
public import PlasmaLean.Design.CircularWallPushNorm

/-! # Distortion of the least energy at prescribed moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def MomentCost (D : Set Space) (B : Space → Space) (e : ℝ) :=
  (∃ V : Space → Space, MemLp V 2 (volume.restrict D) ∧ Moments D B V ∧
      e = ∫ x in D, ‖V x‖^2) ∧
    ∀ V : Space → Space, MemLp V 2 (volume.restrict D) → Moments D B V →
      e ≤ ∫ x in D, ‖V x‖^2

variable {D E : Set Space} {B Y : Space → Space} {e f : ℝ}

theorem MomentCost.transport (h : MomentCost D B e) (k : MomentCost E Y f)
    (cp : IsCompact D) (Φ : Space ≃ₜ Space) (im : Φ '' D = E)
    (reg : ContDiff ℝ 2 Φ) (nz : ∀ x ∈ D, (fderiv ℝ Φ x).det ≠ 0)
    (law : EqOn (pushField Φ B) Y E) {K : ℝ}
    (bd : ∀ x ∈ D, ∀ w : Space, ‖fderiv ℝ Φ x w‖^2 ≤ K * |(fderiv ℝ Φ x).det| * ‖w‖^2) :
    f ≤ K * e := by
  subst E
  obtain ⟨V,mv,mo,rfl⟩ := h.1
  obtain ⟨mem,bound⟩ := push_norm cp Φ V (reg.of_le (by norm_num)) nz mv bd
  apply le_trans (k.2 _ mem _) bound
  intro F hf
  rw [mo.push cp reg nz F hf]
  exact setIntegral_congr_fun (cp.image Φ.continuous).measurableSet
    (fun x hx => congrArg (fun v => inner ℝ v (F x)) (law hx))

theorem ShellProjection.cost {a v : ShellL2 D} (cp : IsCompact D) (p : ShellProjection D a v)
    (eq : ⇑a =ᵐ[volume.restrict D] B) : MomentCost D B (‖v‖^2) := by
  have test (F : Space → Space) :
      (∫ x in D, inner ℝ (a x) (F x)) = ∫ x in D, inner ℝ (B x) (F x) :=
    integral_congr_ae (eq.mono fun x ex => by dsimp only; rw [ex])
  refine ⟨⟨v,Lp.memLp v,fun F hf => (((null_iff cp _ _).mp p.residual) F hf).trans
    (test F),?_⟩,fun V mv m => p.minimizes cp mv (fun F hf => (m F hf).trans (test F).symm)⟩
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem LeastShell.relative_cost {v : ShellL2 D} (a : LeastShell D B v)
    (cp : IsCompact D) (cb : ContinuousOn B D) (test : ClosedTest D Y) :
    MomentCost D (fun x => B x - Y x) (∫ x in D, ‖v x - Y x‖^2) := by
  have mb := shell_mem cp cb
  have my := test.mem cp
  have p := (a.projection cp mb).sub cp (ShellProjection.closed cp test)
  have e : (∫ x in D, ‖v x - Y x‖^2) = ‖v - my.toLp Y‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub v (my.toLp Y),my.coeFn_toLp] with x hx hy
    simp only [real_inner_self_eq_norm_sq,hx,Pi.sub_apply,hy]
  rw [e]
  apply p.cost cp
  filter_upwards [Lp.coeFn_sub (mb.toLp B) (my.toLp Y),mb.coeFn_toLp,my.coeFn_toLp] with x hx hb hy
  simp only [hx,Pi.sub_apply,hb,hy]

end Persist

end PlasmaLean.Circular.Construction.Flow
