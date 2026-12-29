/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkJump

/-! # The sole remaining ideal equation is momentum in the open shell -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}


include u

theorem shell_necessary (a : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y) :
    PiolaBalance (OpenShell v) v.G m.shell μ q σ γ t := by
  intro X c _ h
  have e (x) (hx : x ∉ OpenShell v) : X x = 0 :=
    image_eq_zero_of_notMem_tsupport (show x ∉ tsupport X from fun j => hx (h j))
  have j : EqOn X 0 (closure (core v.R v.z)) := fun x hx => e x (fun f => f.2 hx)
  have d : EqOn X ((0 : Space → Space) ∘ m.shell t) (range (Forms.torusMap v.S v.w)) :=
    fun x hx => e x (fun f => pathComponentIn_subset f.1 hx)
  have k := material_test u a ht w c j (Z:=0) contDiff_const (fun _ _ => rfl) d
  rw [setIntegral_congr_set (shell_null u)] at k
  simpa [first,fieldDiv,divOp] using k

theorem Matching.momentum (s : Matching u Ω R Q γ d T t)
    (h : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (Q t) Y)
    (b : PiolaBalance (OpenShell v) v.G Q μ q σ γ t) (ρ : ℝ) :
    Momentum v W μ p q ρ σ γ (moving Q) t Y := by
  intro X Z V w
  obtain ⟨x,z,c,i₀,o₀,e⟩ := w
  change TestOn (id '' (core v.R v.z)) X at x
  rw [image_id] at x
  change (∫ y in id '' core v.R v.z, spatialWork v.F rest.inner μ p ρ γ t X y) +
    (∫ y in Q t '' (core v.S v.w \ core v.R v.z), spatialWork v.G Q μ q σ γ t Z y) +
    (∫ y in Q t '' (W \ core v.S v.w), first V Y 0 y) = 0
  rw [image_id,Rest.work,Rest.core_work u x,shell_spatial u s.collar b z,
    s.full_work u h c e,s.collar.inner_jump u i₀ γ,s.collar.outer_jump u o₀ γ]
  ring

theorem Matching.equations (s : Matching u Ω R Q γ d T t) (ρ σ : ℝ) :
    Equations v H W μ p q ρ σ γ (moving Q) t ↔
      PiolaBalance (OpenShell v) v.G Q μ q σ γ t := by
  constructor
  · rintro ⟨_,_,m⟩
    have n := shell_necessary (m:=moving Q) (ρ:=ρ) (σ:=σ) (γ:=γ)
      u (motion_on u s.collar univ) (mem_univ t) m
    exact n
  intro b
  obtain ⟨Y,h⟩ := chart_vacuum (outer_side u) (s.collar.chart t)
  exact ⟨Y,h,s.momentum u h b ρ⟩

theorem reduce_solution (s : ∀ t ∈ I, Matching u Ω R Q γ d T t)
    (a : CollarMotion (shellCollar u Ω) W Q) (pr : 0 < ρ) (ps : 0 < σ) (pg : 1 < γ) :
    Solution v H W μ p q ρ σ γ (moving Q) I ↔
    ∀ t ∈ I, PiolaBalance (OpenShell v) v.G Q μ q σ γ t := by
  constructor
  · exact fun w t ht => ((s t ht).equations u ρ σ).mp (w.equations t ht)
  exact fun b => ⟨motion_on u a I,⟨rfl,a.initial,a.initial⟩,pr,ps,pg,
    fun t ht => ((s t ht).equations u ρ σ).mpr (b t ht)⟩

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
