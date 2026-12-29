/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticWork

/-! # One vacuum pressure law for all solutions with a given image history -/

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

namespace Quadratic

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}


/-- The pressure defined by vacuum virtual work. This definition involves
no material paths, masses, adiabatic exponent or interior momentum data. -/
structure VacuumLaw (u : WallData v H μ p q b i o U J D W Ψ C)
    (R : ℝ → Space ≃ₜ Space) (P : ℝ → Plane → ℝ) : Prop where
  initial : ∀ z, P 0 z = ‖v.G (movedPoint Ψ o z)‖^2/2+μ*q
  regular : ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry P) (t,z)) ∧
    FaceRegular o 3 (P t) ∧ (∀ z, 0 < P t z) ∧
    FiniteDensity u (R t) (signedLoad Ψ o R t (P t))

include u

theorem vacuum_law (a : SmoothClock W R) (h : 0 < μ*q) : ∃ P, VacuumLaw u R P := by
  obtain ⟨P,z,r⟩ := pressure_path u a h
  exact ⟨P,z,r⟩

theorem VacuumLaw.path (h : VacuumLaw u R P) (z : Plane) :
    ContDiffAt ℝ 2 (fun t => P t z) 0 :=
  ((h.regular.self_of_nhds.1 z).of_le (by norm_num : (2:ℕ∞ω) ≤ 3)).comp (f:= fun t => (t,z)) (0:ℝ)
    (contDiffAt_id.prodMk contDiffAt_const)

theorem reading_continuous (w : Solution v H W μ p q ρ σ γ m I) (l : t ∈ I)
    (k : Track (core v.S v.w) W (R t) (m.gap t)) :
    Continuous (measured u R m.shell γ t) := by
  obtain ⟨p,j,g⟩ := pressure_cut w.motion.shell (w.motion.shellPos t l) (middle_side u) (μ*q) γ
  have i : R t '' range (movedPoint Ψ o) = m.shell t '' range (movedPoint Ψ o) := by
    rw [u.last,Faces.last u,(R t).image_frontier,k.outer,← (m.gap t).image_frontier,
      shell_image v.dom.oi v.dom.oo v.nested (w.motion.shellImage _ l)]
  have e : measured u R m.shell γ t = p ∘ (R t) ∘ movedPoint Ψ o := by
    ext1 z
    apply Eq.symm
    apply g
    have h := i.subset (mem_image_of_mem (R t) (mem_range_self z))
    rw [u.last] at h ⊢
    exact image_mono (fun x hx =>
      ((shell_face v.dom.oi v.dom.oo v.nested).subset ((Faces.last u).subset hx)).1) h
  rw [e]
  exact j.continuous.comp ((R t).continuous.comp (u.reg.point_smooth o).continuous)

theorem signed_regular (a : SmoothClock W R) {f : Plane → ℝ}
    (c : Continuous f) (s : ∀ y z, o.toTestFace.map y = o.toTestFace.map z → f y = f z) :
    FaceRegular o 0 (signedLoad Ψ o R t f) := by
  refine ⟨contDiff_zero.mpr ((u.reg.area_smooth o).continuous.mul
    ((a.det.continuous.comp (continuous_const.prodMk (u.reg.point_smooth o).continuous)).mul
      c.neg)),?_⟩
  intro y z h
  simp only [signedLoad,movedArea_descends Ψ o _ _ h,movedPoint,h,s _ _ h]

theorem VacuumLaw.readout (h : VacuumLaw u R P) (a : SmoothClock W R)
    (w : Solution v H W μ p q ρ σ γ m I)
    (j : 0 ∈ I) (n : I ∈ 𝓝[>] (0:ℝ)) (i : SurfaceHistory v m R) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), measured u R m.shell γ t = P t := by
  filter_upwards [tracking w a j n i,n,h.regular.filter_mono nhdsWithin_le_nhds] with t k l r
  have b : ∀ y z, o.toTestFace.map y = o.toTestFace.map z →
      measured u R m.shell γ t y = measured u R m.shell γ t z := by
    intro y z e
    simp only [measured,movedPoint,e]
  have v₀ := density_unique u (a.admissible t) (a.smooth_at t)
    (signed_regular u a (reading_continuous u w l k) b)
    (signed_regular u a r.2.1.1.continuous r.2.1.2)
    (pressure_identity u w a l k) r.2.2.2
  funext y
  exact neg_injective (mul_left_cancel₀ (a.pos t (movedPoint Ψ o y)).ne'
    (mul_left_cancel₀ (u.reg.area_pos o y).ne' (congrFun v₀ y)))

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
