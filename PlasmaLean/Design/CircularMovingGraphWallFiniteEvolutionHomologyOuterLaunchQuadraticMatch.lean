/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticLabel

/-! # Pointwise compatibility of the second pressure derivative on every image history -/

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


theorem Two.unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {x y z x' y' z' : E}
    (a : Two f x y z) (b : Two g x' y' z') (h : f =ᶠ[𝓝[>] (0:ℝ)] g) :
    y = y' ∧ z = z' := by
  refine ⟨right_rate a.first b.first h,right_rate a.twice b.twice ?_⟩
  obtain ⟨d,p,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT p] with t ht
  have l : f =ᶠ[𝓝 t] g := (isOpen_Ioo.eventually_mem ht).mono fun _ y => s y
  exact l.deriv_eq

include u

/-- No agreement of vacuum and material labels is assumed. Both the
relative velocity and the second derivative of the relabelling are
fixed by the first material velocity and the prescribed frame. -/
theorem vacuum_jet (h : VacuumLaw u R P) (b : Lift Ψ o P L₀) (r : SmoothClock W R)
    (w : Solution v H W μ p q ρ σ γ m I) (hm : μ ≠ 0)
    (c : Cubic m.shell) (j : 0 ∈ I) (n : I ∈ 𝓝[>] (0:ℝ))
    (i : SurfaceHistory v m R) (z : Plane) :
    let x := movedPoint Ψ o z
    let v₀ := drift m.shell R x
    rate L₀ x v₀ = linear (μ*q) γ (v.G x) (grad m.shell x) ∧
      bend R L₀ x v₀ = curvature (μ*q) γ (v.G x) (grad m.shell x) :=
  (apply_jet (b.smooth z) r.regular w.motion.shell r.initial w.launch.2.1
    (outer_acceleration u w j hm z)).unique (outer_jet u w j hm c z)
    (h.germ u b r w j n i z).symm

def strain (β γ : ℝ) (B : Space) (k r : ℝ) :=
  -(r+(‖B‖^2+2*β*γ)*k)/(‖B‖^2+β*γ)

omit u in
theorem strain_rate {β γ : ℝ} (p : 0 < β) (g : 0 < γ) (B : Space) (k h : ℝ) :
    strain β γ B k (affineRate β γ B k h) = h := by
  have d : 0 < ‖B‖^2+β*γ := by positivity
  unfold strain affineRate
  rw [div_eq_iff d.ne']
  ring

/-- A necessary condition evaluated entirely on the vacuum history and
the affine velocity at the sheet. No transverse derivative is left. -/
def Compatible (_u : WallData v H μ p q b i o U J D W Ψ C)
    (R : ℝ → Space ≃ₜ Space) (L₀ : ℝ × Space → ℝ) (a : ℝ × Space) (γ : ℝ) :=
  ∀ z,
    let x := movedPoint Ψ o z
    let w := Outer.Affine.change a x - Material.velocity R 0 x
    let h := strain (μ*q) γ (v.G x) a.1 (rate L₀ x w)
    bend R L₀ x w = affineBend (μ*q) γ (v.G x) a.1 h

theorem compatible (h : VacuumLaw u R P) (b : Lift Ψ o P L₀) (r : SmoothClock W R)
    (w : Solution v H W μ p q ρ σ γ m I) (hm : 0 < μ*q)
    (c : Cubic m.shell) (j : 0 ∈ I) (n : I ∈ 𝓝[>] (0:ℝ))
    (i : SurfaceHistory v m R) (e : EqOn (Material.velocity m.shell 0)
      (Outer.Affine.change a) (range (Forms.torusMap v.S v.w))) :
    Compatible u R L₀ a γ := by
  intro z
  obtain ⟨f,g⟩ := vacuum_jet u h b r w (left_ne_zero_of_mul hm.ne') c j n i z
  obtain ⟨k,l⟩ := affine_plane u w.motion.shell e z
  have d : drift m.shell R (movedPoint Ψ o z) =
      Outer.Affine.change a (movedPoint Ψ o z) - Material.velocity R 0 (movedPoint Ψ o z) := by
    rw [drift,u.last,e (mem_range_self z)]
  dsimp only
  rw [← d,g,f,k.rate (u.reg.normal_unit o z) l,k.bend (u.reg.normal_unit o z) l,
    strain_rate hm (zero_lt_one.trans w.adiabatic)]

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
