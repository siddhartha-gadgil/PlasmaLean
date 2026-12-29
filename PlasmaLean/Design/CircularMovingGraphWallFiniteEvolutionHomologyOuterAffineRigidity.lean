/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterNecessary

/-! # No translating or dilating one-sided collar at a fixed wall -/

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


/-- A time-dependent open neighborhood in material coordinates is enough.
The affine formula is required on its intersection with the shell alone. -/
def Collar (v : TraceVacuum l j A M G F) (m : Paths) (t : ℝ) (d : ℝ × Space) :=
  ∃ Ω, IsOpen Ω ∧ frontier (core v.S v.w) ⊆ Ω ∧
    EqOn (m.shell t) (move d) (Ω ∩ (core v.S v.w \ core v.R v.z))

include u

theorem Collar.data (h : Collar v m t d) (a : Regular m.shell) :
    Labels v m t d ∧
      ∀ x ∈ range (Forms.torusMap v.S v.w), Material.J m.shell t x = (1+d.1)^3 := by
  obtain ⟨Ω,k,s,e⟩ := h
  have g : ContDiff ℝ 2 (m.shell t) := a.comp (contDiff_const.prodMk contDiff_id)
  have cm : ContDiff ℝ 2 (move d) := (contDiff_id.const_smul _).add contDiff_const
  constructor
  · intro x hx
    have b := (Faces.last u).subset hx
    exact e.closure (m.shell t).continuous cm.continuous
      (k.inter_closure ⟨s b,((shell_face v.dom.oi v.dom.oo v.nested).subset b).1⟩)
  intro x hx
  let A := Ω ∩ (closure (core v.R v.z))ᶜ
  have j : IsOpen A := k.inter isClosed_closure.isOpen_compl
  have f : EqOn (m.shell t) (move d) (A ∩ core v.S v.w) :=
    fun _ y => e ⟨y.1.1,y.2,fun i => y.1.2 (subset_closure i)⟩
  have l : EqOn (fderiv ℝ (m.shell t)) (fderiv ℝ (move d)) (A ∩ core v.S v.w) :=
    fun _ i => (f.eventuallyEq_of_mem ((j.inter v.dom.oo).mem_nhds i)).fderiv_eq
  have b := (Faces.last u).subset hx
  have y : x ∈ A := ⟨s b,fun i => pathComponentIn_subset (v.nested i) hx⟩
  have q := l.closure (g.continuous_fderiv (by norm_num)) (cm.continuous_fderiv (by norm_num))
    (j.inter_closure ⟨y,frontier_subset_closure b⟩)
  rw [Material.J,Material.F,q,(move_derivative d x).fderiv]
  change LinearMap.det ((1+d.1) • (LinearMap.id : Space →ₗ[ℝ] Space)) = _
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  simp [Space]

variable (pm : 0 ≤ μ) (pq : q ≤ p) (p₀ : 0 ≤ q)
    (w : Solution v H W μ p q ρ σ γ m I) (hn : IsPreconnected I) (z : 0 ∈ I)
    (h : ∀ t ∈ I, ∃ d, Collar v m t d)
include pm pq p₀ w hn z h

theorem collar_rigid (ht : t ∈ I) (b : Collar v m t d) : d = 0 := by
  apply rigid_jacobian u pm pq p₀ w hn z _ ht (b.data u w.motion.shell).1
  intro s hs
  obtain ⟨d,g⟩ := h s hs
  exact ⟨d,g.data u w.motion.shell⟩

theorem fixed (ht : t ∈ I) :
    EqOn (m.shell t) id (range (Forms.torusMap v.S v.w)) ∧
    m.gap t '' range (Forms.torusMap v.S v.w) = range (Forms.torusMap v.S v.w) ∧
    ∃ Ω, IsOpen Ω ∧ frontier (core v.S v.w) ⊆ Ω ∧
      EqOn (m.shell t) id (Ω ∩ (core v.S v.w \ core v.R v.z)) := by
  obtain ⟨d,g⟩ := h t ht
  have l := collar_rigid u pm pq p₀ w hn z h ht g
  subst d
  have e : move 0 = id := by ext1 x; simp [move]
  have y : Labels v m t 0 := (g.data u w.motion.shell).1
  unfold Labels at y
  rw [e] at y
  obtain ⟨Ω,k,j,f⟩ := g
  rw [e] at f
  refine ⟨y,?_,Ω,k,j,f⟩
  rw [Faces.last u,← shell_image v.dom.oi v.dom.oo v.nested (w.motion.shellImage _ ht),
    ← Faces.last u,y.image_eq,image_id]

theorem vacuum (ht : t ∈ I) :
    m.gap t '' core v.S v.w = core v.S v.w ∧
    m.gap t '' (W \ core v.S v.w) = W \ core v.S v.w ∧
    ∀ Y, Gap.Static (W \ core v.S v.w) (H+v.correction.Y) (m.gap t) Y →
      Y =ᵐ[volume.restrict (W \ core v.S v.w)] (H+v.correction.Y) := by
  apply fixed_vacuum u w hn z _ ht
  intro s hs
  rw [← Faces.last u]
  exact (fixed u pm pq p₀ w hn z h hs).2.1

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
