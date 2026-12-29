/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFiniteLift

/-! # Realizing compactly supported collar displacements by charts -/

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


variable {Q : ℝ → Space ≃ₜ Space} {A₀ : ℝ → Space → Space}

structure CollarMotion (Ω W : Set Space) (Q : ℝ → Space ≃ₜ Space) : Prop where
  initial : Q 0 = Homeomorph.refl _
  reg : ContDiff ℝ 3 (fun z : ℝ × Space => Q z.1 z.2)
  chart : ∀ t, Chart W (displacement Q t) (Q t)
  support : ∃ K, IsCompact K ∧ K ⊆ Ω ∧ ∀ t, tsupport (displacement Q t) ⊆ K

theorem CollarMotion.regular (a : CollarMotion Ω W Q) : Regular Q :=
  a.reg.of_le (by norm_num)

theorem CollarMotion.positive (a : CollarMotion Ω W Q) (t : ℝ) (x : Space) :
    0 < Material.J Q t x := Gap.positive (a.chart t) x

theorem chart_path (k : IsCompact K) (w : K ⊆ W) (v : K ⊆ Ω)
    (d : ContDiff ℝ 3 (Function.uncurry A₀)) (z : A₀ 0 = 0)
    (s : ∀ t, tsupport (A₀ t) ⊆ K) :
    ∃ Q, CollarMotion Ω W Q ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, Q t x = x + A₀ t x := by
  obtain ⟨N,n,q⟩ := initial_size k (d.of_le (by norm_num)) z s
  obtain ⟨δ,p,h⟩ := charts
  obtain ⟨θ,c,e,i⟩ := scalar_clock (lt_min zero_lt_one (div_pos p n))
  have y (t : ℝ) : ContDiff ℝ 2 (A₀ (θ t)) :=
    (d.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have u (t : ℝ) := (mul_comm _ _).trans_le ((le_div_iff₀ n).mp
    ((e t).trans (min_le_right _ _)))
  choose Q r using fun t => h (u t) (y t) (q _ ((e t).trans (min_le_left _ _))) ((s _).trans w)
  have m (t) : displacement Q t = A₀ (θ t) := by
    funext x
    change Q t x - x = _
    rw [(r t).chart,add_sub_cancel_left]
  refine ⟨Q,⟨?_,?_,?_,⟨K,k,v,?_⟩⟩,?_⟩
  · ext1 x
    rw [(r 0).chart,i.self_of_nhds,id,z,Pi.zero_apply,add_zero]
    rfl
  · have f : (fun z : ℝ × Space => Q z.1 z.2) =
        fun z => z.2 + A₀ (θ z.1) z.2 := funext fun z => (r z.1).chart _
    rw [f]
    exact contDiff_snd.add (d.comp (((c.of_le (by norm_num)).comp contDiff_fst).prodMk contDiff_snd))
  · intro t
    rw [m]
    exact r _
  · intro t
    rw [m]
    exact s _
  filter_upwards [i] with t ht x
  rw [(r t).chart,ht]
  rfl

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
