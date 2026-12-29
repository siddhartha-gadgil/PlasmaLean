/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteDensity
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchProject

/-! # Positive scalar pressure from finite vacuum work -/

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


theorem uniform_positive {P : ℝ → Plane → ℝ}
    (a : ∀ z, ContinuousAt (Function.uncurry P) (0,z))
    (b : ∀ z, 0 < P 0 z) (d : ∀ᶠ t in 𝓝 (0:ℝ), FaceRegular o 3 (P t)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, 0 < P t z := by
  let A := {w : ℝ × Plane | 0 < P w.1 w.2}
  have h : {(0:ℝ)} ×ˢ angularCell ⊆ interior A := by
    rintro ⟨t,z⟩ ⟨rfl : t = 0,_⟩
    exact mem_interior_iff_mem_nhds.mpr ((a z).eventually (lt_mem_nhds (b z)))
  have c : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  obtain ⟨U,V,u,_,e,f,g⟩ := generalized_tube_lemma isCompact_singleton c isOpen_interior h
  filter_upwards [u.mem_nhds (e (mem_singleton _)),d] with t ht q z
  obtain ⟨y,k,m,_⟩ := equivalent o z
  rw [← q.2 _ _ m]
  exact interior_subset (g (show (t,y) ∈ U ×ˢ V from ⟨ht,f k⟩))

def signedLoad (Ψ : Space ≃ₜ Space) (o : CurvedFace) (R : ℝ → Space ≃ₜ Space)
    (t : ℝ) (p : Plane → ℝ) (z : Plane) :=
  movedArea Ψ o z * (Material.J R t (movedPoint Ψ o z) * -p z)

include u

theorem pressure_path (a : SmoothClock W R) (p₀ : 0 < μ*q) :
    ∃ P : ℝ → Plane → ℝ, (∀ z, P 0 z = ‖v.G (movedPoint Ψ o z)‖^2 / 2 + μ*q) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry P) (t,z)) ∧
        FaceRegular o 3 (P t) ∧ (∀ z, 0 < P t z) ∧
        FiniteDensity u (R t) (signedLoad Ψ o R t (P t)) := by
  obtain ⟨h,i,s⟩ := finite_density u a
  let D := fun t z => movedArea Ψ o z * Material.J R t (movedPoint Ψ o z)
  have d (t z) : 0 < D t z := by
    obtain ⟨_,g⟩ := a.chart t
    exact mul_pos (u.reg.area_pos o z) (Gap.positive g _)
  have c : ContDiff ℝ 3 (Function.uncurry D) :=
    (((u.reg.area_smooth o).of_le (by norm_num)).comp contDiff_snd).mul
      ((a.det.of_le (by norm_num)).comp (contDiff_fst.prodMk
        (((u.reg.point_smooth o).of_le (by norm_num)).comp contDiff_snd)))
  let P := fun t z => -h t z / D t z
  have m (z) : P 0 z = ‖v.G (movedPoint Ψ o z)‖^2 / 2 + μ*q := by
    simp only [P,i,staticDensity,D,first_J a.initial,mul_one]
    have r := u.reg.area_pos o z
    field_simp
  have l : ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, ContDiffAt ℝ 3 (Function.uncurry P) (t,z)) ∧
      FaceRegular o 3 (P t) := by
    filter_upwards [s] with t f
    have j (z) : ContDiffAt ℝ 3 (Function.uncurry P) (t,z) :=
      (f.1 z).neg.div c.contDiffAt (d t z).ne'
    refine ⟨j,⟨?_,?_⟩⟩
    · rw [contDiff_iff_contDiffAt]
      exact fun z => (j z).comp z (contDiffAt_const.prodMk contDiffAt_id)
    intro y z e
    simp only [P,D,f.2.1.2 _ _ e,movedArea_descends Ψ o _ _ e,movedPoint,e]
  have g := uniform_positive (P:=P) (fun z => (l.self_of_nhds.1 z).continuousAt)
    (fun z => by rw [m]; positivity) (l.mono fun _ k => k.2)
  refine ⟨P,m,?_⟩
  filter_upwards [s,l,g] with t w x e
  refine ⟨x.1,x.2,e,?_⟩
  have eq : signedLoad Ψ o R t (P t) = h t := by
    funext z
    rw [signedLoad,← mul_assoc]
    change D t z * -(-h t z / D t z) = h t z
    field_simp [(d t z).ne']
  rw [eq]
  exact w.2.2

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
