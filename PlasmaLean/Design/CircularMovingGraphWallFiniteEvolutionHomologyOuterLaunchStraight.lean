/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchRigid

/-! # Straight initial motion for any smooth wall-supported velocity -/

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


/-- A motion obeying the entire kinematic boundary problem at every
time. It is exactly linear in time on some launch interval. -/
theorem straight (v : TraceVacuum l j A M G F) (h : ContDiff ℝ 2 V)
    (k : HasCompactSupport V) (s : tsupport V ⊆ W) :
    ∃ R, MotionOn v W (Drift.paths R) univ ∧ R 0 = Homeomorph.refl _ ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ∀ x, R t x = x + t • V x) ∧
      Material.velocity R 0 = V ∧ Material.acceleration R 0 = 0 := by
  let L := fun t : ℝ => t • V
  have g : ContDiff ℝ 2 (Function.uncurry L) :=
    contDiff_fst.smul (h.comp contDiff_snd)
  have p (t : ℝ) : tsupport (L t) ⊆ tsupport V := tsupport_smul_subset_right (fun _ => t) V
  obtain ⟨N,n,q⟩ := initial_size k g (by simp [L]) p
  obtain ⟨δ,pδ,c⟩ := charts
  let η := min 1 (δ/N)
  have l : 0 < η := lt_min zero_lt_one (div_pos pδ n)
  obtain ⟨G,j,b,e⟩ := Outer.Affine.trim l
  let θ := fun t : ℝ => (G (t,0)).1
  have d : ContDiff ℝ 2 θ := j.fst.comp (contDiff_id.prodMk contDiff_const)
  have y (t : ℝ) : |θ t| ≤ η := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (G (t,0))).trans (b _)
  have i : θ =ᶠ[𝓝 (0:ℝ)] id := by
    filter_upwards [continuous_id.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖id (0:ℝ)‖ < η/2 by simpa using half_pos l))] with t ht
    exact congrArg Prod.fst (e (t,0) (by simpa using ht))
  have u (t) := (mul_comm _ _).trans_le ((le_div_iff₀ n).mp
    ((y t).trans (min_le_right _ _)))
  choose R r using fun t => c (u t) (contDiff_const.smul h)
    (q _ ((y t).trans (min_le_left _ _))) ((p _).trans s)
  have f : Regular R := by
    have w : (fun z : ℝ × Space => R z.1 z.2) =
        fun z => z.2 + θ z.1 • V z.2 := funext fun z => (r z.1).chart _
    rw [Regular,w]
    exact contDiff_snd.add ((d.comp contDiff_fst).smul (h.comp contDiff_snd))
  have a : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, R t x = x + t • V x := by
    filter_upwards [i] with t ht x
    rw [(r t).chart,ht]
    rfl
  have av : ∀ᶠ t in 𝓝 (0:ℝ), Material.velocity R t = V := by
    filter_upwards [eventually_eventually_nhds.mpr a] with t ht
    ext1 x
    have w : HasDerivAt (fun s => s • V x) (V x) t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const (V x)
    exact ((w.const_add x).congr_of_eventuallyEq (ht.mono fun _ h => h x)).deriv
  refine ⟨R,⟨f,f,f,fun t _ x _ => Gap.positive (r t) x,
    fun t _ x _ => Gap.positive (r t) x,?_,fun _ _ => rfl,fun _ _ => rfl⟩,
    ?_,a,av.self_of_nhds,?_⟩
  · intro t _
    change Chart W (displacement R t) (R t)
    have v : displacement R t = L (θ t) := by
      funext x
      change R t x - x = _
      rw [(r t).chart,add_sub_cancel_left]
      rfl
    rw [v]
    exact r t
  · ext1 x
    rw [a.self_of_nhds,zero_smul,add_zero]
    rfl
  funext x
  exact ((hasDerivAt_const (0:ℝ) (V x)).congr_of_eventuallyEq
    (av.mono fun _ h => congrFun h x)).deriv

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
