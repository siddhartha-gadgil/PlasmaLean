/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchStationaryEq
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchMixedWork

/-! # Vacuum action on fixed angular labels along a finite path -/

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


open scoped ShapeCoefficient
variable {Φ : Space ≃ₜ Space}

def labelWork (_u : WallData v H μ p q b i o U J D W Ψ C)
    (Φ : Space ≃ₜ Space) (T : Plane → Space) :=
  Classical.epsilon fun z : ℝ => ∃ Z Y : Space → Space, ContDiff ℝ 2 Z ∧
    EqOn Z 0 Wᶜ ∧ Z ∘ movedPoint Ψ o = T ∧
    Gap.Static (W \ core v.S v.w) (H+v.correction.Y) Φ Y ∧
    chartWork (W \ core v.S v.w) Φ Y Z = z

/-- Angular translation and physical time are independent variables. -/
def JointAction (Ψ : Space ≃ₜ Space) (o : CurvedFace) (W : Set Space)
    (L : ℝ → (Plane → Space) → ℝ) :=
  ∀ e : Plane, ∃ A : Plane → ShapeCoefficient →L[ℝ] ℝ, ContDiffAt ℝ 13 A 0 ∧
    ∀ᶠ p in 𝓝 (0:Plane), ∀ Z : Space → Space, ContDiff ℝ 2 Z → EqOn Z 0 Wᶜ →
      ∀ G : ShapeCoefficient, (∀ x, G x = fderiv ℝ Z x) →
        L p.1 (fun z => Z (movedPoint Ψ o (z+p.2 • e))) = A p G

include u

theorem label_work (g : Chart W V Φ) (b : ContDiff ℝ 3 Φ)
    (m : Gap.Static (W \ core v.S v.w) (H+v.correction.Y) Φ Y)
    (z : ContDiff ℝ 2 Z) (r : EqOn Z 0 Wᶜ) :
    labelWork u Φ (Z ∘ movedPoint Ψ o) = chartWork (W \ core v.S v.w) Φ Y Z := by
  let P := fun t : ℝ => ∃ X Y : Space → Space, ContDiff ℝ 2 X ∧ EqOn X 0 Wᶜ ∧
    X ∘ movedPoint Ψ o = Z ∘ movedPoint Ψ o ∧
    Gap.Static (W \ core v.S v.w) (H+v.correction.Y) Φ Y ∧
    chartWork (W \ core v.S v.w) Φ Y X = t
  have a : ∃ t, P t := ⟨_,Z,Y,z,r,rfl,m,rfl⟩
  obtain ⟨X,U,c,d,h,n,e⟩ := Classical.epsilon_spec a
  refine e.symm.trans ((work_unique (outer_side u) n m X).trans (work_normal u g b m c d z r ?_))
  funext y
  have k : X (movedPoint Ψ o y) = Z (movedPoint Ψ o y) := congrFun h y
  simp only [trace,pulledTest,k]

theorem joint_action (a : SmoothClock W R) :
    JointAction Ψ o W (fun t => labelWork u (R t)) := by
  intro e
  obtain ⟨Q,l⟩ := angular u e
  have h := mixed_charts u.wall.cp a l.toSmoothClock
  obtain ⟨F,c,g⟩ := h.action (outer_side u) (gap_visible u)
  refine ⟨F,c,?_⟩
  filter_upwards [g] with p d Z z w G i
  obtain ⟨_,k⟩ := h.chart p
  obtain ⟨_,j⟩ := a.chart p.1
  obtain ⟨Y,m⟩ := chart_vacuum (outer_side u) j
  have n := l.track v.dom.oo a p.1 p.2
  have f := Track.static u n k j m
  obtain ⟨v₀,w₀⟩ := l.toSmoothClock.compose_test z w p.2
  have b : ContDiff ℝ 3 (R p.1) :=
    (a.reg.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have r := label_work u j b m v₀ w₀
  simp only [Function.comp_def,l.labels] at r
  rw [r,d Z z G i Y f,n.gap]
  rfl

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
