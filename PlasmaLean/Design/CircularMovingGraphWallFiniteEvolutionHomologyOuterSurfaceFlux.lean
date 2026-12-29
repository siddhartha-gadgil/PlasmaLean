/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterPiolaGauss

/-! # Invariance of surface work under tangential changes of labels -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem pull_eq {Φ : Space ≃ₜ Space} (a : RegularMove Ψ)
    (h : EqOn X V (Φ '' range (movedPoint Ψ o))) :
    movedFlux Ψ o (fluxPull Φ X) = movedFlux Ψ o (fluxPull Φ V) := by
  apply flux_eq a
  intro y hy
  rw [fluxPull,fluxPull,h (mem_image_of_mem _ hy)]

theorem pull_zero {Φ : Space ≃ₜ Space} (a : RegularMove Ψ)
    (h : EqOn X 0 (Φ '' range (movedPoint Ψ o))) :
    movedFlux Ψ o (fluxPull Φ X) = 0 := by
  rw [pull_eq a h,flux_rate a]
  simp [areaRate,fluxPull]

include u

theorem remove_inner (a : MotionOn v W m I) (ht : t ∈ I) (c : ContDiff ℝ 1 X) :
    movedFlux Ψ o (fluxPull (m.shell t) X) = movedFlux Ψ o (fluxPull (m.gap t) X) := by
  let E := m.gap t '' range (Forms.torusMap v.S v.w)
  let D := m.gap t '' range (Forms.torusMap v.R v.z)
  have i₀ : IsClosed D := (v.dom.inner.periodicTorus.isCompact_range_torusMap.image
    (m.gap t).continuous).isClosed
  have j : IsClosed E := (v.dom.outer.periodicTorus.isCompact_range_torusMap.image
    (m.gap t).continuous).isClosed
  have s : E ⊆ Dᶜ := by
    rintro _ ⟨x,hx,rfl⟩ k
    have l := (m.gap t).injective.mem_set_image.mp k
    exact pathComponentIn_subset (v.nested (frontier_subset_closure ((Faces.first u).subset l))) hx
  obtain ⟨χ,d,_,z,e⟩ := exists_contDiff_support_eq_eq_one_iff (n:=1) i₀.isOpen_compl j s
  have k : ContDiff ℝ 1 (χ • X) := (show ContDiff ℝ 1 χ by simpa using d).smul c
  have p : EqOn (χ • X) X E := by
    intro x hx
    rw [Pi.smul_apply',(e x).mp hx,one_smul]
  have q : EqOn (χ • X) 0 D := by
    intro x hx
    have l : χ x = 0 := by_contra fun n => (z.subset n) hx
    rw [Pi.smul_apply',l,zero_smul,Pi.zero_apply]
  obtain ⟨_,r,b⟩ := MotionOn.face_images u a ht
  have p₁ := pull_eq u.reg (Φ:=m.shell t) (o:=o) (X:=χ • X) (V:=X)
    (by rw [u.last,b]; exact p)
  have p₂ := pull_eq u.reg (Φ:=m.gap t) (o:=o) (X:=χ • X) (V:=X)
    (by rw [u.last]; exact p)
  have q₁ := pull_zero u.reg (Φ:=m.shell t) (o:=i) (X:=χ • X)
    (by rw [u.first,r]; exact q)
  have q₂ := pull_zero u.reg (Φ:=m.gap t) (o:=i) (X:=χ • X)
    (by rw [u.first]; exact q)
  have y := shell_gauss u a.shell (a.shellPos t ht) k
  have v₀ : Oriented m.gap t (core v.S v.w \ core v.R v.z) :=
    fun x _ => Gap.positive (a.chart t ht) x
  rw [a.shellImage t ht,shell_gauss u a.gap v₀ k,p₁,p₂,q₁,q₂] at y
  exact neg_injective (by simpa only [zero_sub] using y.symm)

theorem surface_flux (a : MotionOn v W m I) (ht : t ∈ I) (c : ContDiff ℝ 1 X)
    (b : Regular R) (p : Oriented R t (core v.S v.w))
    (e : R t '' core v.S v.w = m.gap t '' core v.S v.w) :
    movedFlux Ψ o (fluxPull (m.shell t) X) = movedFlux Ψ o (fluxPull (R t) X) := by
  have k : Oriented m.gap t (core v.S v.w) := fun x _ => Gap.positive (a.chart t ht) x
  rw [remove_inner u a ht c]
  apply neg_injective
  rw [← full_gauss u b p c,← full_gauss u a.gap k c,e]

end Slip

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
