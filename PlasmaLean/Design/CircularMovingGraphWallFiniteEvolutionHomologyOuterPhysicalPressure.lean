/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterSurfaceFlux

/-! # Total pressure in spatial coordinates near the outer sheet -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Slip

open Outer.Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


def pressure (B : Space → Space) (R : ℝ → Space ≃ₜ Space)
    (p γ t : ℝ) (y : Space) : ℝ :=
  ‖pushField (R t) B y‖^2 / 2 + p * (density (R t) y)^γ

theorem pull_pressure (h : 0 < Material.J R t x) (B : Space → Space) (p γ : ℝ) :
    pressure B R p γ t (R t x) =
      ‖(Material.J R t x)⁻¹ • Material.F R t x (B x)‖^2 / 2 +
        p * ((Material.J R t x)⁻¹)^γ := by
  have a : 0 < (fderiv ℝ (R t) x).det := h
  rw [pressure,pushField,density,(R t).symm_apply_apply,abs_of_pos a]
  rfl

theorem pressure_regular (a : Regular R) (j : 0 < Material.J R t x)
    (k : ContDiffAt ℝ 1 B x) (p γ : ℝ) :
    ContDiffAt ℝ 1 (pressure B R p γ t) (R t x) := by
  have i : ContDiff ℝ 1 (Material.J R t) := (smooth_J a).comp (contDiff_const.prodMk contDiff_id)
  have f : ContDiff ℝ 1 (Material.F R t) := (smooth_F a).comp (contDiff_const.prodMk contDiff_id)
  have b : ContDiffAt ℝ 1 ((Material.J R t)⁻¹) x := i.contDiffAt.inv j.ne'
  have h := ((b.smul (f.contDiffAt.clm_apply k)).norm_sq ℝ).div_const (2:ℝ)
  have w : ContDiffAt ℝ 1 (fun y => p * ((Material.J R t y)⁻¹)^γ) x :=
    contDiffAt_const.mul (b.rpow_const_of_ne (inv_ne_zero j.ne'))
  have c : ContDiffAt ℝ 1 (pressure B R p γ t ∘ R t) x := by
    apply (h.add w).congr_of_eventuallyEq
    filter_upwards [i.continuous.continuousAt.eventually (lt_mem_nhds j)] with y hy
    exact pull_pressure hy B p γ
  have d := (smooth_inverse a j).of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  have e : ContDiffAt ℝ 1 (pressure B R p γ t ∘ R t) ((R t).symm (R t x)) := by
    rw [Homeomorph.symm_apply_apply]
    exact c
  simpa only [Function.comp_assoc,(R t).self_comp_symm,Function.comp_id] using e.comp (R t x) d

theorem pressure_cut (a : Regular R) (j : Oriented R t D) (k : Side D B)
    (p γ : ℝ) :
    ∃ P : Space → ℝ, ContDiff ℝ 1 P ∧ EqOn P (pressure B R p γ t) (R t '' closure D) := by
  let Ω := {y | ContDiffAt ℝ 1 (pressure B R p γ t) y}
  have h : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 1 (pressure B R p γ t) x from hx).eventually (by norm_num)
  have e : R t '' closure D ⊆ Ω := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,o,s,b⟩ := k.ext
    exact pressure_regular a (j _ hx) (b.contDiffAt (o.mem_nhds (s hx))) p γ
  have f : ContDiffOn ℝ 1 (pressure B R p γ t) Ω :=
    fun x hx => (show ContDiffAt ℝ 1 (pressure B R p γ t) x from hx).contDiffWithinAt
  obtain ⟨P,c,_,r⟩ := cut_regular (k.cp.image (R t).continuous) h e (by norm_num) f
  exact ⟨P,c,fun x hx => (r x hx).self_of_nhds⟩

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
