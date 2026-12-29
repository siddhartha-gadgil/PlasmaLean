/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchGalerkinMoments

/-! # Momentum vanishing is a linear condition on C¹ material tests -/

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

variable {ι : Type} [Fintype ι] {D : Set Space}
    {Y W : ι → Space → Space} {F : Space → Space} {x : Space} {t : ℝ}
variable {B X : Space → Space} {S : ℝ → Space ≃ₜ Space}
    {μ σ q γ : ℝ} {K Ω : Set Space}
variable {T : ℝ → Space ≃ₜ Space} {z : ℝ → ι → ℝ} {U : Set Space}


variable {L : Set (Space → Space)}

theorem Observed.span (b : Side D B) (a : CollarMotion Ω U T)
    (tests : ∀ W ∈ L, Test D W) (h : ∀ W ∈ L, Observed D B T μ q σ γ t W)
    (X) (x : X ∈ Submodule.span ℝ L) : Observed D B T μ q σ γ t X := by
  have j (W : Space → Space) (c : ContDiff ℝ 1 W) :=
    piola_integrable a.regular (fun y _ => a.positive t y) b.cp b.md (side_mem b)
      μ q σ γ (W:=W) (fun _ _ => c.contDiffAt)
  suffices ContDiff ℝ 1 X ∧ Observed D B T μ q σ γ t X from this.2
  induction x using Submodule.span_induction with
  | mem v e => exact ⟨(tests _ e).1,h _ e⟩
  | zero =>
    refine ⟨contDiff_const,?_⟩
    simp [Observed,piolaWork,Material.contract]
  | add v w _ _ i k =>
    have f : piolaWork B T μ q σ γ t (v+w) =
        piolaWork B T μ q σ γ t v + piolaWork B T μ q σ γ t w := by
      ext1 y
      simp only [piolaWork,Material.contract,Pi.add_apply,
        fderiv_add (i.1.differentiable one_ne_zero _) (k.1.differentiable one_ne_zero _),
        ContinuousLinearMap.comp_add,map_add,inner_add_left]
      ring
    refine ⟨i.1.add k.1,?_⟩
    have m := i.2
    have n := k.2
    unfold Observed at m n ⊢
    simp only [f,Pi.add_apply]
    rw [integral_add (j _ i.1) (j _ k.1),m,n,add_zero]
  | smul c v _ i =>
    have f : piolaWork B T μ q σ γ t (c • v) =
        fun x => c * piolaWork B T μ q σ γ t v x := by
      ext1 y
      simp only [piolaWork,Material.contract,Pi.smul_apply,
        fderiv_const_smul (i.1.differentiable one_ne_zero _),ContinuousLinearMap.comp_smul,
        map_smul,real_inner_smul_left,smul_eq_mul]
      ring
    refine ⟨i.1.const_smul c,?_⟩
    have m := i.2
    unfold Observed at m ⊢
    rw [f,integral_const_mul,m,mul_zero]

/-- The compact set is allowed to depend on the tests. The same
compact set works on the entire time germ. -/
structure Modified (D : Set Space) (S T : ℝ → Space ≃ₜ Space) : Prop where
  velocity : Material.velocity T 0 = Material.velocity S 0
  acceleration : Material.acceleration T 0 = Material.acceleration S 0
  support : ∃ K, IsCompact K ∧ K ⊆ D ∧ ∀ᶠ t in 𝓝 (0:ℝ), EqOn (T t) (S t) Kᶜ

theorem Acts.modified (h : Acts S T Y z) (b : Columns D Y) (a : Regular S) :
    Modified D S T := by
  obtain ⟨K,k,l,j⟩ := b.fixed
  refine ⟨(h.initial a).1,(h.initial a).2,K,k,l,?_⟩
  filter_upwards [h.action] with t e x hx
  rw [e,Pi.add_apply,image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport (shift Y (z t)) from fun v => hx (j _ v)),add_zero]

theorem Modified.off (h : Modified D S T) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∉ D, ⇑(T t) =ᶠ[𝓝 x] ⇑(S t) := by
  obtain ⟨K,k,l,j⟩ := h.support
  filter_upwards [j] with t e x hx
  exact e.eventuallyEq_of_mem (k.isClosed.isOpen_compl.mem_nhds
    (show x ∉ K from fun v => hx (l v)))

/-- Solvability for any finite list of C¹ interior tests and all of
their linear combinations. -/
theorem finite_tests (a : CollarMotion K U S) (b : Side D B) (o : IsOpen D)
    (m : μ*σ ≠ 0) (n : PiolaBalance D B S μ q σ γ 0)
    (l : K ⊆ Ω) (g : D ⊆ Ω) (r : Ω ⊆ U)
    (f : L.Finite) (tests : ∀ W ∈ L, Test D W) :
    ∃ T, CollarMotion Ω U T ∧ Modified D S T ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ X ∈ Submodule.span ℝ L, Observed D B T μ q σ γ t X := by
  obtain ⟨J,j,s,d⟩ := exists_linearIndependent ℝ L
  let _ := (f.subset j).fintype
  obtain ⟨Y,h⟩ := dual b (W:=fun i : J => i.val) (fun i => tests _ (j i.property)) o d
  obtain ⟨T,z,c,e,v⟩ := finite_motion a b h m n l g r
  refine ⟨T,c,e.modified h.toColumns a.regular,?_⟩
  filter_upwards [v] with t u X x
  exact Observed.span b c (fun y hy => tests y (j hy)) (fun y hy => u ⟨y,hy⟩) X (s.symm ▸ x)

end Galerkin

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
