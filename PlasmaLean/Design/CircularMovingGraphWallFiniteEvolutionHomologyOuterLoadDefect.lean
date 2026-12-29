/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterWorkLoad

/-! # Work lost through a departure from uniform compression -/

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

namespace Affine

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem rest_jac (t : ℝ) (x : Space) : Material.J rest.shell t x = 1 := by
  change (fderiv ℝ id x).det = _
  rw [fderiv_id]
  exact LinearMap.det_id

theorem load_model (h : 0 < r) (z : Space) (p γ : ℝ) :
    load r (r^3) z p γ = r⁻¹ ^ 2 * load 1 1 z p γ + p * Jump.defect r γ := by
  rw [load,load,Real.rpow_neg (pow_nonneg h.le _) γ,← Real.inv_rpow (pow_nonneg h.le _),
    ← inv_pow,Real.one_rpow,Jump.defect]
  field_simp
  ring

include u

theorem load_integrable (a : MotionOn v W m I) (ht : t ∈ I) (c : ContDiff ℝ 1 X) (r γ : ℝ) :
    Integrable (fun y => -tractionLoad Ψ o v.G m.shell t r (μ*q) γ y * areaRate Ψ o X y)
      cellMeasure := by
  have d : Continuous (movedPoint Ψ o) := u.last.symm ▸ v.dom.outer.contDiff_torusMap.continuous
  have j : Continuous (Material.J m.shell t) :=
    (smooth_J a.shell).continuous.comp (continuous_const.prodMk continuous_id)
  have p (y) : Material.J m.shell t (movedPoint Ψ o y) ≠ 0 := by
    rw [u.last]
    exact (shell_positive u a ht y).ne'
  obtain ⟨Ω,k,l,g⟩ := (middle_side u).ext
  have b : Continuous (v.G ∘ movedPoint Ψ o) := by
    apply g.continuousOn.comp_continuous d
    intro x
    rw [u.last]
    exact l (((shell_face v.dom.oi v.dom.oo v.nested).subset
      ((Faces.last u).subset (mem_range_self x))).1)
  have y : Continuous (areaRate Ψ o X) := (u.reg.area_smooth o).continuous.mul
    ((c.continuous.comp d).inner (u.reg.normal_smooth o).continuous)
  have f := j.comp d
  have i : Continuous (tractionLoad Ψ o v.G m.shell t r (μ*q) γ) :=
    continuous_const.mul ((((((f.inv₀ p).mul continuous_const).pow 2).mul
      (b.norm.pow 2)).div_const 2).add
      (continuous_const.mul (f.rpow_const fun x => Or.inl (p x))))
  exact cell_integrable (i.neg.mul y)

theorem transfer_eq (a : MotionOn v W m I) (ht : t ∈ I)
    (c : ContDiff ℝ 1 X) (pr : 0 < r) (γ : ℝ) :
    transfer Ψ o v.G m.shell t r (μ*q) γ X =
      power Ψ o v.G m.shell t r (μ*q) γ X -
      r⁻¹ ^ 2 * power Ψ o v.G rest.shell t 1 (μ*q) γ X +
      μ*q * Jump.defect r γ * movedFlux Ψ o X := by
  have h := load_integrable u a ht c r γ
  have k := load_integrable u (Rest.motion v W I) ht c 1 γ
  have l := area_int u c
  rw [transfer,power,power,flux_rate u.reg,← integral_const_mul,← integral_const_mul,
    ← integral_sub h (k.const_mul _),← integral_add (h.sub' (k.const_mul _)) (l.const_mul _)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [mismatch,tractionLoad,rest_jac,load_model pr]
  ring

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
