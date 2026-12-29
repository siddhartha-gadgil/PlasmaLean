/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterTest

/-! # Outer pressure work in the moving equilibrium equations -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable (a : Ray (core v.S v.w) W R V δ N) (hs : s ∈ Ioo (-δ) δ)
    (h : Collar (core v.R v.z) (core v.S v.w) W m t (1+s))
    (g : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y)
include u a hs h g ht w


omit h in
theorem region_balance (img : m.gap t '' core v.S v.w = R s '' core v.S v.w)
    (l : IsOpen Ω) (j : Ω ⊆ (closure (core v.R v.z))ᶜ)
    (b : EqOn (m.shell t) (fun y => (1+s) • y + 0) (Ω ∩ (core v.S v.w \ core v.R v.z)))
    (f : ContDiff ℝ 1 X) (k : HasCompactSupport X) (v₀ : tsupport X ⊆ Ω)
    (d : EqOn X id (range (Forms.torusMap v.S v.w))) :
    (1+s)⁻¹ ^ 2 * virial v μ p q + effort (W \ core v.S v.w) R s Y -
      μ*q * Jump.defect (1+s) γ * (volume.real (core v.S v.w) * 3) =
      -(μ*σ * (∫ x in core v.S v.w \ core v.R v.z, ⟪X x,acceleration m.shell t x⟫)) := by
  have i : m.gap t '' (W \ core v.S v.w) = R s '' (W \ core v.S v.w) := by
    rw [gap_image (g.chart t ht),gap_image (a.charts s hs),img]
  have j₀ : EqOn X 0 (closure (core v.R v.z)) :=
    fun _ hx => image_eq_zero_of_notMem_tsupport (fun z => j (v₀ z) hx)
  obtain ⟨z,y⟩ := a.pull hs v.dom.oo v.nested j
    img (g.shellImage _ ht) b v₀
  have r := w _ _ _ (region_test u a hs img f d y)
  have z₀ : spatialWork v.F m.inner μ p ρ γ t 0 = 0 := by
    ext x
    simp [spatialWork,first,fieldDiv,divOp]
  rw [z₀,Jump.work (a.scale _ hs) l b v₀ z (middle_side u) g.shell (g.shellPos _ ht)
    Jump.shell_interior f (Jump.transported_smooth _ _ f),surface_work u f d j₀,
    shell_divergence u f k d j₀,i] at r
  simp only [Pi.zero_apply,integral_zero,zero_add] at r
  unfold effort
  linarith only [r]

theorem balance (l : IsOpen Ω) (j : Ω ⊆ (closure (core v.R v.z))ᶜ)
    (b : EqOn (m.shell t) (fun y => (1+s) • y + 0) (Ω ∩ (core v.S v.w \ core v.R v.z)))
    (f : ContDiff ℝ 1 X) (k : HasCompactSupport X) (v₀ : tsupport X ⊆ Ω)
    (d : EqOn X id (range (Forms.torusMap v.S v.w))) :
    (1+s)⁻¹ ^ 2 * virial v μ p q + effort (W \ core v.S v.w) R s Y -
      μ*q * Jump.defect (1+s) γ * (volume.real (core v.S v.w) * 3) =
      -(μ*σ * (∫ x in core v.S v.w \ core v.R v.z, ⟪X x,acceleration m.shell t x⟫)) :=
  region_balance u a hs g ht w (Relative.cell h.small (a.relative hs) (same u a hs h))
    l j b f k v₀ d

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
