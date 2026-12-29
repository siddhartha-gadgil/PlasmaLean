/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallLimit
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallInterior

/-! # First-order traces of rough square-integrable vacuum stresses -/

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

variable {D W : Set Space} {V Y Z : Space → Space} {R : ℝ}


structure WeakTrace (W D : Set Space) (Y : Space → Space)
    (L : (Space → Space) → ℝ) : Prop where
  open_wall : IsOpen W
  compact : IsCompact (closure W)
  inside : D ⊆ W
  measurable : MeasurableSet D
  finite : MemLp Y 2 (volume.restrict D)
  face : ∃ K, IsCompact K ∧ K ⊆ W ∩ closure D ∧
    ∀ X Z : Space → Space, EqOn X Z K → L X = L Z
  lim : ∀ (X : ℕ → Space → Space) (Z : Space → Space), (∀ n, Continuous (X n)) →
    Continuous Z → (∀ x, Tendsto (fun p : ℕ × Space => X p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (Z x))) → Tendsto (fun n => L (X n)) atTop (𝓝 (L Z))
  work : ∀ Z, ContDiff ℝ 2 Z → EqOn Z 0 Wᶜ → (∫ x in D, first Z Y 0 x) = L Z

namespace WeakTrace

variable {L : (Space → Space) → ℝ} (a : WeakTrace W D Y L)
include a

theorem cp : IsCompact (closure D) :=
  a.compact.of_isClosed_subset isClosed_closure (closure_mono a.inside)

theorem interior (c : ContDiff ℝ 1 V) (s : tsupport V ⊆ W) :
    (∫ x in D, first V Y 0 x) = L V := by
  have k : HasCompactSupport V := a.compact.of_isClosed_subset
    (isClosed_tsupport _) (s.trans subset_closure)
  obtain ⟨X,b,w,v,d⟩ := smooth_interior c k a.open_wall s
  obtain ⟨C,h⟩ := a.cp.exists_bound_of_continuousOn
    (c.continuous_fderiv one_ne_zero).continuousOn
  have r : ∀ᶠ n in atTop, ∀ x ∈ D, ‖fderiv ℝ (X n) x‖ ≤ C+1 := by
    have t : ∀ x ∈ closure D, ∀ᶠ p : ℕ × Space in atTop ×ˢ 𝓝 x,
        ‖fderiv ℝ (X p.1) p.2‖ ≤ C+1 :=
      fun x hx => (d x).norm.eventually (ge_mem_nhds (lt_add_of_le_of_pos (h x hx) zero_lt_one))
    filter_upwards [uniform_event (P:=fun n x => ‖fderiv ℝ (X n) x‖ ≤ C+1) a.cp t] with n l x hx
    exact l x (subset_closure hx)
  have i := first_limit (V:=V) a.cp a.measurable a.finite
    (fun n => (b n).of_le (by norm_num)) r
    (fun x _ => (d x).comp (show Tendsto (fun n : ℕ => (n,x)) atTop (atTop ×ˢ 𝓝 x) from
      tendsto_id.prodMk tendsto_const_nhds))
  apply tendsto_nhds_unique i
  refine (a.lim X V (fun n => (b n).continuous) c.continuous v).congr' ?_
  filter_upwards [w] with n hn
  exact (a.work _ (b n) hn).symm

theorem global (c : ContDiff ℝ 1 V) (w : EqOn V 0 Wᶜ) :
    (∫ x in D, first V Y 0 x) = L V := by
  obtain ⟨X,b,⟨C,h⟩,d⟩ := interior_tests a.compact a.open_wall c w
  have i := first_limit (V:=V) a.cp a.measurable a.finite (fun n => (b n).1)
    (Eventually.of_forall fun n x hx => h _ _ (a.inside hx)) (fun x hx => by
      apply tendsto_const_nhds.congr'
      filter_upwards [(d x (a.inside hx)).curry] with n hn
      exact ((show X n =ᶠ[𝓝 x] V from hn).fderiv_eq (𝕜:=ℝ)).symm)
  obtain ⟨K,k,j,e⟩ := a.face
  have f := uniform_event (P:=fun n x => X n x = V x) k (fun x hx => d _ (j hx).1)
  apply tendsto_nhds_unique i
  apply tendsto_const_nhds.congr'
  filter_upwards [f] with n hn
  exact ((a.interior (b n).1 (b n).2).trans (e _ _ (fun x hx => hn x hx))).symm

theorem virtual (c : TestOn D V) (w : EqOn V 0 Wᶜ) :
    (∫ x in D, first V Y 0 x) = L V := by
  obtain ⟨X,b,_,z,f⟩ := Rest.extend a.cp c
  obtain ⟨K,_,j,e⟩ := a.face
  rw [← e X V (fun x hx => (f x (j hx).2).self_of_nhds),
    ← a.global b (fun x hx => z x (w hx))]
  apply setIntegral_congr_fun a.measurable
  intro x hx
  rw [first,first,fieldDiv,fieldDiv,(f x (subset_closure hx)).fderiv_eq]

end WeakTrace

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
