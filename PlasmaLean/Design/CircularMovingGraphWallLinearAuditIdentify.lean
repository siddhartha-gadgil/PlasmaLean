/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditMode

/-! # The two half-order sequences are the coefficients of the Green traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

theorem surface_coeff (i : CurvedFace) {f : Label} (c : Continuous f) (k : FaceMode) :
    WallLinear.coefficients i (surface c) k = WallLinear.coefficients i f k := by
  rw [weighted_coeff i (Lp.memLp (surface c)),weighted_coeff i (surface_mem c)]
  congr 2
  apply integral_congr_ae
  filter_upwards [(surface_mem c).coeFn_toLp] with z hz
  change surface c z = _ at hz
  rw [hz]

theorem fourier (h : Normal u s) (a : Labels u s) (x : s.V) (k : FaceMode) :
    h.h x k = WallLinear.coefficients i (a.f x) k ∧
    h.g x k = WallLinear.coefficients o (a.g x) k := by
  have c := (lp.evalCLM ℝ (fun _ : FaceMode => ℂ) 2 k).continuous
  constructor
  · refine s.dense.induction_on (p:=fun x => h.h x k = WallLinear.coefficients i (a.f x) k) x
      (isClosed_eq (c.comp h.h.continuous) ((mode_cont i k).comp a.f.continuous)) ?_
    intro y
    rw [h.first_eq,a.inner,surface_coeff]
    rfl
  refine s.dense.induction_on (p:=fun x => h.g x k = WallLinear.coefficients o (a.g x) k) x
    (isClosed_eq (c.comp h.g.continuous) ((mode_cont o k).comp a.g.continuous)) ?_
  intro y
  rw [h.last_eq,a.outer,surface_coeff]
  rfl

/-- Every displacement has common normal traces from the two sides,
and their weighted half-order Fourier coefficients are exactly the
observables carried by the wave group. -/
theorem identification (r : Evolution u s) (m : 0 < μ) (g : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) :
    ∃ a : Labels u s, ∀ x : s.V,
      (∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
        green (Core v) (coreField v ρ (s.j x)) (r.strain.d₁ x) φ =
        -heightWork (movedPoint Ψ i) (a.f x) φ) ∧
      (∀ φ : Space → ℝ, ContDiff ℝ 1 φ →
        green (Middle v) (shellField v σ (s.j x)) (r.strain.d₂ x) φ =
          heightWork (movedPoint Ψ i) (a.f x) φ - heightWork (movedPoint Ψ o) (a.g x) φ) ∧
      ∀ k : FaceMode, r.normal.h x k = WallLinear.coefficients i (a.f x) k ∧
        r.normal.g x k = WallLinear.coefficients o (a.g x) k := by
  obtain ⟨a⟩ := labels_exist u s m g
  exact ⟨a,fun x => ⟨fun _ c => core_trace u s r.strain a hr x c,
    fun _ c => shell_trace u s r.strain a hs x c,fourier u s r.normal a x⟩⟩

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
