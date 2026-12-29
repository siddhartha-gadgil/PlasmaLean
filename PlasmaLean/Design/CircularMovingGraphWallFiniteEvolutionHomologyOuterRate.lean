/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterBalance
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterFaces

/-! # The radial equilibrium law for a general adiabatic exponent -/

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
theorem region_force (img : m.gap t '' core v.S v.w = R s '' core v.S v.w)
    (mat : Radial (core v.R v.z) (core v.S v.w) m t (1+s)) :
    (1+s)⁻¹ ^ 2 * virial v μ p q + effort (W \ core v.S v.w) R s Y =
      μ*q * Jump.defect (1+s) γ * (volume.real (core v.S v.w) * 3) := by
  obtain ⟨U,o,k,b⟩ := mat
  have j : range (Forms.torusMap v.S v.w) ⊆ U \ closure (core v.R v.z) := by
    intro x hx
    have e := (Faces.last u).subset hx
    exact ⟨k e,fun i => pathComponentIn_subset (v.nested i) hx⟩
  have c := v.dom.outer.periodicTorus.isCompact_range_torusMap
  have op := o.sdiff (isClosed_closure (s := core v.R v.z))
  obtain ⟨Z,l⟩ := Jump.thin op c j (range_nonempty _)
  have n := graph_range_null (v.dom.outer.contDiff_torusMap.differentiable (by norm_num))
  have d := ((l.inertia n (middle_side u).cp g.shell t).const_mul (μ*σ)).neg
  rw [mul_zero,neg_zero] at d
  have eq : Tendsto (fun _ : ℕ => (1+s)⁻¹ ^ 2 * virial v μ p q +
      effort (W \ core v.S v.w) R s Y -
      μ*q * Jump.defect (1+s) γ * (volume.real (core v.S v.w) * 3)) atTop (𝓝 0) := by
    apply d.congr'
    apply Eventually.of_forall
    intro i
    have j₀ : EqOn (m.shell t) (fun y => (1+s) • y + 0)
        ((U \ closure (core v.R v.z)) ∩ (core v.S v.w \ core v.R v.z)) :=
      fun y hy => (b ⟨hy.1.1,hy.2⟩).trans (add_zero _).symm
    exact (region_balance u a hs g ht w img op (sdiff_subset_compl _ _) j₀
      (l.smooth i) (l.compact i) (l.inside i) (l.trace i)).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds eq)

theorem force :
    (1+s)⁻¹ ^ 2 * virial v μ p q + effort (W \ core v.S v.w) R s Y =
      μ*q * Jump.defect (1+s) γ * (volume.real (core v.S v.w) * 3) :=
  region_force u a hs g ht w (Relative.cell h.small (a.relative hs) (same u a hs h)) h.shell

omit h in
theorem region_rate (img : m.gap t '' core v.S v.w = R s '' core v.S v.w)
    (mat : Radial (core v.R v.z) (core v.S v.w) m t (1+s))
    (b : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (R s) Y) :
    HasDerivAt (reduced v H W μ p q R)
      (6 * volume.real (core v.S v.w) * (μ*q) * (1+s)^2 * (((1+s)⁻¹ ^ 3)^γ - 1)) s := by
  have y := derivative u a hs b
  rw [region_force u a hs g ht w img mat] at y
  convert y using 1
  rw [Jump.defect]
  have p := a.scale _ hs
  field_simp
  ring

theorem rate (b : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y) :
    HasDerivAt (reduced v H W μ p q R)
      (6 * volume.real (core v.S v.w) * (μ*q) * (1+s)^2 * (((1+s)⁻¹ ^ 3)^γ - 1)) s :=
  region_rate u a hs g ht w (Relative.cell h.small (a.relative hs) (same u a hs h))
    h.shell (static u a hs h b)

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
