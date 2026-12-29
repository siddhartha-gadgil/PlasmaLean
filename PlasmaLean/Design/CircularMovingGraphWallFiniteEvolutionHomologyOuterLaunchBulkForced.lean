/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkFrame

/-! # Necessity of the scalar boundary equation for arbitrary collar motions -/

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

theorem scalar_forced (a : SmoothClock W R) (b : CollarMotion (shellCollar u Ω) W Q)
    (h : ∀ y, Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y))
    (k : Track (core v.S v.w) W (Q t) (R t))
    (w : Equations v H W μ p q ρ σ γ (moving Q) t) :
    Response u R γ t (materialDensity Ψ o Q t) := by
  have d : ∀ z, 0 < materialDensity Ψ o Q t z := fun _ => inv_pos.mpr (b.positive t _)
  refine ⟨⟨?_,?_⟩,d,?_⟩
  · have c : ContDiff ℝ 1 (Material.J Q t) :=
      (smooth_J b.regular).comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_zero.mpr ((c.continuous.comp (u.reg.point_smooth o).continuous).inv₀
      (fun _ => (b.positive t _).ne'))
  · intro y z e
    simp only [materialDensity,movedPoint,e]
  obtain ⟨Y,n,m⟩ := w
  intro U r Z c e
  have l := Track.static u k (b.chart t) (a.admissible t) r
  have v₀ := field_unique (outer_side u) l n
  obtain ⟨z,x⟩ := a.compose_test c e t
  have g := pressure_work u (motion_on u b univ) (mem_univ t) m (z.of_le (by norm_num)) x
  change (∫ y in Q t '' (W \ core _ _), first (Z ∘ (R t).symm) Y 0 y) =
    movedFlux Ψ o (fluxPull (Q t) ((-pressure _ Q _ _ t) • _)) at g
  have j : chartWork (W \ core v.S v.w) (R t) U Z =
      ∫ y in Q t '' (W \ core v.S v.w), first (Z ∘ (R t).symm) Y 0 y := by
    rw [chartWork,← k.gap]
    apply integral_congr_ae
    filter_upwards [v₀] with y hy
    simp [first,total,hy]
  rw [j,g,Outer.Affine.flux_rate u.reg]
  apply integral_congr_ae
  filter_upwards with y
  have f : Material.J Q t (movedPoint Ψ o y) = (materialDensity Ψ o Q t y)⁻¹ :=
    (inv_inv _).symm
  have q := (shear_pair (γ:=γ) u a b (h y) (rank_one u a b h y) f (Z ∘ (R t).symm)).symm
  rwa [Function.comp_assoc,Homeomorph.symm_comp_self,Function.comp_id] at q

theorem equations_iff (a : SmoothClock W R) (b : CollarMotion (shellCollar u Ω) W Q)
    (h : ∀ y, Q t (movedPoint Ψ o y) = R t (movedPoint Ψ o y))
    (k : Track (core v.S v.w) W (Q t) (R t))
    (ρ σ γ : ℝ) :
    Equations v H W μ p q ρ σ γ (moving Q) t ↔
      Response u R γ t (materialDensity Ψ o Q t) ∧
      PiolaBalance (OpenShell v) v.G Q μ q σ γ t := by
  have f (r : Response u R γ t (materialDensity Ψ o Q t)) :
      Matching u Ω R Q γ (materialDensity Ψ o Q) (relativeColumn Ψ o R Q) t :=
    ⟨a,b,k,r,h,determine_frame u a b h rfl⟩
  constructor
  · intro e
    have j := scalar_forced u a b h k e
    exact ⟨j,((f j).equations u ρ σ).mp e⟩
  exact fun w => ((f w.1).equations u ρ σ).mpr w.2

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
