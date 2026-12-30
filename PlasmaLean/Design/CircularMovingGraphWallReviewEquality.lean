/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallVariation

/-! # Local uniqueness of the material flow and of the moving vacuum energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {f g : Label} {Φ : ℝ → Space ≃ₜ Space}

namespace Review

variable {Z : Space → Space} {Θ : ℝ → Space ≃ₜ Space}

def Follows (Z : Space → Space) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  Φ 0 = Homeomorph.refl _ ∧
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, HasDerivAt (fun s => Φ s x) (Z (Φ t x)) t

theorem Follows.unique (cz : ContDiff ℝ 2 Z) (kz : HasCompactSupport Z)
    (h : Follows Z Φ) (l : Follows Z Θ) : Φ =ᶠ[𝓝 0] Θ := by
  obtain ⟨C,bound⟩ := (kz.fderiv ℝ).exists_bound_of_continuous (cz.continuous_fderiv (by norm_num))
  have lip : LipschitzWith ⟨C,(norm_nonneg _).trans (bound 0)⟩ Z :=
    lipschitzWith_of_nnNorm_fderiv_le (cz.differentiable (by norm_num)) (fun x => bound x)
  obtain ⟨r,p,m⟩ := nhds_basis_closedBall.mem_iff.mp (h.2.and l.2)
  have u : Icc (-r) r ⊆ closedBall (0:ℝ) r := by
    intro x hx
    simpa [mem_closedBall,Real.dist_eq,abs_le] using hx
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr p) p] with t ht
  ext1 x
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => Z) (s := fun _ => univ)
    (f := fun s => Φ s x) (g := fun s => Θ s x)
    (fun _ _ => lip.lipschitzOnWith) (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr p,p⟩)
    (fun _ hy => ((m (u hy)).1 x).continuousAt.continuousWithinAt)
    (fun _ hy => (m (u (Ioo_subset_Icc_self hy))).1 x) (fun _ _ => trivial)
    (fun _ hy => ((m (u hy)).2 x).continuousAt.continuousWithinAt)
    (fun _ hy => (m (u (Ioo_subset_Icc_self hy))).2 x) (fun _ _ => trivial)
    (by rw [h.1,l.1]) ht

theorem minimum_eq {a b r : ℝ} (s : MinimumAt W D V B r a)
    (t : MinimumAt W D V B r b) : a = b := by
  obtain ⟨R,h,_,_,_,_,_,x,m,i,o⟩ := s
  obtain ⟨S,k,_,_,_,_,_,y,n,j,p⟩ := t
  have e : R = S := Homeomorph.ext fun z => (h z).trans (k z).symm
  subst S
  by_cases q : x = y
  · subst y
    exact i.symm.trans j
  have ab := (o y n (Ne.symm q)).trans_eq j
  exact (ab.asymm ((p x m q).trans_eq i)).elim

end Review

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
