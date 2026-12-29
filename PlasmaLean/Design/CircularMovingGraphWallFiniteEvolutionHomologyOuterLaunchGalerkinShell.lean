/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinSpan

/-! # Preservation of the common vacuum problem by the interior correction -/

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

namespace Galerkin

open Quadratic


variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ}

variable {z : Plane} {a : ℝ × Space}
variable {P : ℝ → Plane → ℝ}
variable {S T : ℝ → Space ≃ₜ Space} {L₀ : Set (Space → Space)} {τ δ₀ : ℝ}


include u

theorem side : Side (OpenShell v) v.G := by
  have m : OpenShell v ⊆ core v.S v.w \ core v.R v.z :=
    fun _ h => ⟨h.1,fun x => h.2 (subset_closure x)⟩
  have s := middle_side u
  obtain ⟨O,o,p,c⟩ := s.ext
  exact ⟨s.cp.of_isClosed_subset isClosed_closure (closure_mono m),
    (v.dom.oo.sdiff isClosed_closure).measurableSet,⟨O,o,(closure_mono m).trans p,c⟩,
    fun x hx => s.curl x (m hx),fun x hx => s.div x (m hx)⟩

theorem inside : OpenShell v ⊆ shellCollar u univ := by
  intro x h
  refine ⟨⟨mem_univ _,?_⟩,h.2⟩
  have y := h.1
  rw [← u.outer] at y
  obtain ⟨z,hz,e⟩ := y
  by_contra f
  have r : z = x := Ψ.injective (e.trans (u.fix f).symm)
  exact f (r ▸ u.wall.gap (subset_closure hz))

theorem outside (z : Plane) : movedPoint Ψ o z ∉ OpenShell v := by
  rw [u.last]
  exact fun h => pathComponentIn_subset h.1 (mem_range_self z)

theorem enlarge (c : CollarMotion (shellCollar u Ω) W Q) :
    CollarMotion (shellCollar u univ) W Q := by
  obtain ⟨K,k,l,n⟩ := c.support
  exact ⟨c.initial,c.reg,c.chart,K,k,fun _ h => ⟨⟨mem_univ _,(l h).1.2⟩,(l h).2⟩,n⟩

theorem ball_enlarge (a : Ballistic u Ω γ R Q P) :
    Ballistic u univ γ R Q P :=
  ⟨a.given,a.linearClock,enlarge u a.collar,a.linearShell,a.traction,a.common,
    a.swing,a.spatial,a.pressure⟩

theorem preserve (h : Prepared u Ω γ R Q S P d)
    (a : CollarMotion (shellCollar u univ) W T) (j : Modified (OpenShell v) S T) :
    Prepared u univ γ R Q T P d := by
  have r := ball_enlarge u h.straight
  have c : Correction Ψ o Q T (repair Ψ o Q d) := by
    refine ⟨j.velocity.trans h.correction.launch,j.acceleration.trans h.correction.force,?_⟩
    filter_upwards [j.off,h.correction.frame] with t l y z
    have i := l _ (outside u z)
    exact ⟨i.self_of_nhds.trans (y z).1,(i.fderiv_eq (𝕜:=ℝ)).trans (y z).2⟩
  exact ⟨r,a,h.density,c,r.matching u a h.density c⟩

theorem prepare_finite (h : Prepared u Ω γ R Q S P d) (m : μ*σ ≠ 0)
    (f : L₀.Finite) (tests : ∀ X ∈ L₀, Test (OpenShell v) X) :
    ∃ T, Prepared u univ γ R Q T P d ∧ Modified (OpenShell v) S T ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ X ∈ Submodule.span ℝ L₀,
        Observed (OpenShell v) v.G T μ q σ γ t X := by
  obtain ⟨T,c,j,w⟩ := finite_tests (enlarge u h.collar) (side u)
    (v.dom.oo.sdiff isClosed_closure) m (h.initial_balance u σ) Subset.rfl
      (inside u) (fun _ hx => hx.1.2) f tests
  exact ⟨T,preserve u h c j,j,w⟩

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
