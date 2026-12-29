/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterComparison

/-! # Comparison energy for arbitrary motion of the center -/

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

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d e : ℝ × Space} {c : Space}


theorem move_derivative (d : ℝ × Space) (x : Space) :
    HasFDerivAt (move d) ((1+d.1) • ContinuousLinearMap.id ℝ Space) x :=
  ((hasFDerivAt_id x).const_smul (1+d.1)).add_const d.2

theorem Comparison.jac (a : Comparison E W R φ f M) (o : IsOpen E) (hx : x ∈ E) (t : ℝ) :
    pathJac (lift φ (f t)) 1 x = (1+(f t).1)^3 := by
  have e : ⇑(R t) =ᶠ[𝓝 x] move (f t) := by
    filter_upwards [o.mem_nhds hx] with y hy
    exact a.applied t (subset_closure hy)
  rw [← (a.charts t).jac,e.fderiv_eq,(move_derivative _ _).fderiv]
  change LinearMap.det ((1+(f t).1) • (LinearMap.id : Space →ₗ[ℝ] Space)) = _
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  simp [Space]

theorem Comparison.compression (a : Comparison E W R φ f M) (t : ℝ)
    (o : IsOpen E) (m : D ⊆ E) (d : MeasurableSet D) (p : ℝ) :
    (∫ x in D, Nonlinear.compression (lift φ (f t)) (fun _ => 1) p (4/3) x) =
      volume.real D * (p * thermal (f t).1) := by
  rw [← smul_eq_mul,← setIntegral_const]
  apply setIntegral_congr_fun d
  intro x hx
  rw [Nonlinear.compression,a.jac o (m hx)]
  exact heat_scale (a.scale t) p

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}

def potential (v : TraceVacuum l j A M G F) (H : Space → Space) (W : Set Space)
    (μ p q γ : ℝ) (R : ℝ → Space ≃ₜ Space) (f : ℝ → ℝ × Space) (t : ℝ) :=
  totalEnergy v H W μ p q 0 0 (4/3) (Drift.paths R) t -
    volume.real (core v.S v.w) * (μ*q * thermal (f t).1) +
    volume.real (core v.S v.w) * heat (μ*q) γ ((1+(f t).1)^3) 1

include u

theorem realize (a : Comparison (core v.S v.w) W R φ f N) (t γ : ℝ) :
    ∃ y : Trial v W (4/3),
      y.internal (lift φ (f t)) μ p q - volume.real (core v.S v.w) * (μ*q * thermal (f t).1) =
        volume.real (core v.R v.z) * (μ*(p-q) * thermal (f t).1) ∧
      y.changeEnergy H (lift φ (f t)) μ p q - volume.real (core v.S v.w) * (μ*q * thermal (f t).1) +
          volume.real (core v.S v.w) * heat (μ*q) γ ((1+(f t).1)^3) 1 =
        potential v H W μ p q γ R f t - potential v H W μ p q γ R f 0 := by
  have w := a.charts t
  have e := outer_side u
  have d := inner_side v
  have g := middle_side u
  obtain ⟨Z,z,_⟩ := Gap.optimizer (R:=R) (t:=t) e w
  let y : Trial v W (4/3) := { Trial.reference u (4/3) with
    Z := Z-(H+v.correction.Y)
    outer := z.null }
  refine ⟨y,?_,?_⟩
  · have b := subset_closure.trans v.nested
    have k : volume (core v.S v.w) ≠ ⊤ :=
      ((measure_mono subset_closure).trans_lt v.dom.co.measure_lt_top).ne
    simp only [Trial.internal,y,Trial.reference,a.compression t v.dom.oo b d.md,
      a.compression t v.dom.oo sdiff_subset g.md]
    rw [measureReal_sdiff b d.md k]
    ring
  have b : heat (μ*q) γ 1 1 = 0 := by simp [heat]
  simp only [Trial.changeEnergy,y,Trial.reference,w.reference_change d,w.reference_change g,
    vacuum_change e.md (a.smooth_lift t) w,add_sub_cancel,Gap.energy e.md w]
  simp only [potential,totalEnergy,Drift.paths,kinetic,mul_zero,zero_mul,integral_zero,
    a.launch,Prod.fst_zero,thermal_zero,a.base,Rest.vacuum_energy u,z.value e w,add_zero,one_pow,b]
  ring

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
