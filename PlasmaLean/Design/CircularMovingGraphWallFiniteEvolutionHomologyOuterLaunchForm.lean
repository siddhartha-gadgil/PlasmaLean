/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchDescend

/-! # A formula for the response using only the initial wall vacuum problem -/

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
variable {d : ℝ × Space}


/-- On all normal labels with a C¹ lift the exterior problem has a unique
solution. The fallback is used only to make this a total function. -/
def exteriorCost (_u : WallData v H μ p q b i o U J D W Ψ C) (g : Plane → ℝ) : ℝ := by
  classical
  exact if h : ∃ T, WallResponse v H W g T then
    vacuumCost Ψ o v H W g h.choose else 0

def form (u : WallData v H μ p q b i o U J D W Ψ C) (g h : Plane → ℝ) :=
  (exteriorCost u (g+h) - exteriorCost u g - exteriorCost u h)/2

include u

theorem cost_eq (c : ContDiff ℝ 1 V)
    {T : ShellL2 (W \ core v.S v.w)} (t : WallResponse v H W (trace Ψ o V) T) :
    exteriorCost u (trace Ψ o V) = vacuumCost Ψ o v H W (trace Ψ o V) T := by
  have h := (u.stable _ _ _ _ (plasma_test c i o Ψ)).1
  rw [exteriorCost,dite_eq_left h.exists,h.unique h.exists.choose_spec t]

theorem reduced_diagonal (c : ContDiff ℝ 2 V) (s : tsupport V ⊆ W) :
    reduced u (c.of_le (by norm_num)) (c.of_le (by norm_num)) =
      exteriorCost u (trace Ψ o V) := by
  have d : ContDiff ℝ 1 V := c.of_le (by norm_num)
  rw [cost_eq u d (projected_response u d s),reduced,traction_static u d,
    vacuum_diagonal u c s d]

theorem reduced_sum (c : ContDiff ℝ 1 V) (e : ContDiff ℝ 1 Z)
    (k : HasCompactSupport V) (l : HasCompactSupport Z) :
    let a : ContDiff ℝ 1 (V+Z) := c.add e
    reduced u a a = reduced u c c + 2*reduced u c e + reduced u e e := by
  have m := k.add l
  dsimp only
  rw [reduced_add u _ c e,reduced_symm u _ c m,reduced_symm u _ e m,
    reduced_add u c c e,reduced_add u e c e,reduced_symm u e c l]
  ring

theorem form_compact (c : ContDiff ℝ 2 V) (e : ContDiff ℝ 2 Z)
    (s : tsupport V ⊆ W) (r : tsupport Z ⊆ W) :
    reduced u (c.of_le (by norm_num)) (e.of_le (by norm_num)) =
      form u (trace Ψ o V) (trace Ψ o Z) := by
  have a : ContDiff ℝ 2 (V+Z) := c.add e
  have w : tsupport (V+Z) ⊆ W := (tsupport_add V Z).trans (union_subset s r)
  have h := reduced_sum u (c.of_le (by norm_num)) (e.of_le (by norm_num))
    (wall_compact u (wall_zero s)) (wall_compact u (wall_zero r))
  dsimp only at h
  rw [form,← trace_add,← reduced_diagonal u a w,← reduced_diagonal u c s,
    ← reduced_diagonal u e r,h]
  ring

/-- Off-diagonal vacuum work is the polarization of the diagonal
minimum-energy cost even for tests supported up to the wall. -/
theorem form_eq (c : ContDiff ℝ 2 V) (e : ContDiff ℝ 2 Z)
    (s : EqOn V 0 Wᶜ) (r : EqOn Z 0 Wᶜ) :
    reduced u (c.of_le (by norm_num)) (e.of_le (by norm_num)) =
      form u (trace Ψ o V) (trace Ψ o Z) := by
  obtain ⟨A,d,k,h,i⟩ := wall_lift u c
  obtain ⟨B,f,l,b,j⟩ := wall_lift u e
  rw [reduced_descends u c s e r f (wall_zero b) j.symm,
    reduced_symm u _ _ (wall_compact u s),
    reduced_descends u f (wall_zero b) c s d (wall_zero h) i.symm,
    reduced_symm u _ _ l,form_compact u d f h b,i,j]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
