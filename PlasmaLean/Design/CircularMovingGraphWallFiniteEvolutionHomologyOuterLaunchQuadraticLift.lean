/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticReadout

/-! # Measuring the pressure in slipping material coordinates -/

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
variable {L₀ : ℝ × Space → ℝ}


/-- A joint time and space extension, needed only near the reference face. -/
structure Lift (Ψ : Space ≃ₜ Space) (o : CurvedFace) (P : ℝ → Plane → ℝ)
    (L : ℝ × Space → ℝ) : Prop where
  smooth : ∀ z, ContDiffAt ℝ 2 L (0,movedPoint Ψ o z)
  reads : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, L (t,movedPoint Ψ o z) = P t z

theorem angular {n : ℕ∞ω} {f : Plane → ℝ} (d : FaceRegular o n f) : Periodic f := by
  constructor
  · intro x y
    exact d.2 _ _ (by simpa using! o.emb.periodicTorus.torusMap_add_θ (x,y))
  intro x y
  exact d.2 _ _ (by simpa using! o.emb.periodicTorus.torusMap_add_φ (x,y))

include u

theorem VacuumLaw.lift (h : VacuumLaw u R P) : ∃ L, Lift Ψ o P L := by
  obtain ⟨A,v,k⟩ := FourierTest.branches o u.reg
  refine ⟨fun y => P y.1 (A y.2),?_,?_⟩
  · intro z
    obtain ⟨a,c,j⟩ := k _ (mem_range_self z)
    have d : ContDiffAt ℝ 2 (fun y : ℝ × Space => (y.1,a y.2)) (0,movedPoint Ψ o z) :=
      contDiffAt_fst.prodMk (c.comp (0,movedPoint Ψ o z) contDiffAt_snd)
    have r : ContDiffAt ℝ 2 (Function.uncurry P) (0,a (movedPoint Ψ o z)) :=
      (h.regular.self_of_nhds.1 _).of_le (by norm_num)
    apply (r.comp (0,movedPoint Ψ o z) d).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (0,movedPoint Ψ o z)).eventually h.regular,
      (continuous_snd.tendsto (0,movedPoint Ψ o z)).eventually j] with y b f
    exact f _ (angular b.2.1)
  filter_upwards [h.regular] with t b z using v _ (angular b.2.1) z

/-- The vacuum pressure read along a material label. -/
def along (R Q : ℝ → Space ≃ₜ Space) (x : Space) (t : ℝ) :=
  (t,label R Q t x)

theorem VacuumLaw.germ (h : VacuumLaw u R P) (b : Lift Ψ o P L₀) (a : SmoothClock W R)
    (w : Solution v H W μ p q ρ σ γ m I)
    (j : 0 ∈ I) (n : I ∈ 𝓝[>] (0:ℝ)) (i : SurfaceHistory v m R) (z : Plane) :
    surfaceLoad u m.shell γ z =ᶠ[𝓝[>] (0:ℝ)]
      L₀ ∘ along R m.shell (movedPoint Ψ o z) := by
  have l : movedPoint Ψ o z ∈ frontier (core v.S v.w) := by
    rw [← Faces.last u,← u.last]
    exact mem_range_self z
  filter_upwards [h.readout u a w j n i,n,b.reads.filter_mono nhdsWithin_le_nhds,
    stays_on_face u w n i l] with t e g p₀ x
  obtain ⟨y,f⟩ := x
  have r : 0 < Material.J m.shell t (movedPoint Ψ o z) := by
    rw [u.last]
    exact shell_positive u w.motion g z
  rw [surface_load u r,Function.comp_apply,along,← f,p₀,← e,measured,f,label,
    Homeomorph.apply_symm_apply]

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
