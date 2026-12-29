/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpTrace
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpLimit

/-! # Weak necessity of the four-thirds exponent at a moving contact -/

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

namespace Jump

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {φ : Space → ℝ} {k T : ℝ} {P : ℝ → Space ≃ₜ Space}

variable {m : Paths} {r : ℝ} {c : Space} {Ω : Set Space} {X V : Space → Space}


include u

/-- A one-instant obstruction. The maps on the two sides need only have the
prescribed affine values in a neighborhood of the initial sheet. Their time
derivatives and accelerations are unrestricted. The vacuum field is arbitrary. -/
theorem necessary (a : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y)
    (h : Collar (core v.R v.z) (core v.S v.w) Ω r c m t) :
    μ * (p-q) * defect r γ = 0 := by
  have b := v.dom.inner.periodicTorus.isCompact_range_torusMap
  obtain ⟨Z,l⟩ := thin h.opened b ((Faces.first u).subset.trans h.contains) (range_nonempty _)
  have n := graph_range_null (v.dom.inner.contDiff_torusMap.differentiable (by norm_num))
  have f := (l.inertia n v.dom.ci a.inner t).const_mul (μ*ρ)
  have g := (l.inertia n (middle_side u).cp a.shell t).const_mul (μ*σ)
  have d : Tendsto (fun _ : ℕ => μ * (p-q) * defect r γ *
      (volume.real (core v.R v.z) * 3)) atTop (𝓝 0) := by
    have j := f.add g
    rw [mul_zero,mul_zero,add_zero] at j
    apply j.congr'
    apply Eventually.of_forall
    intro i
    have e := weak u a ht w h (l.smooth i) (l.compact i) (l.inside i)
    rw [divergence u (l.smooth i) (l.compact i) (l.trace i)] at e
    exact e.symm
  have z := tendsto_nhds_unique tendsto_const_nhds d
  exact (mul_eq_zero.mp z).resolve_right (mul_pos (volume_pos u) (by norm_num)).ne'

theorem gamma (pm : μ ≠ 0) (pq : p ≠ q)
    (w : Solution v H W μ p q ρ σ γ m I) (ht : t ∈ I)
    (h : Collar (core v.R v.z) (core v.S v.w) Ω r c m t) (n : r ≠ 1) :
    γ = (4:ℝ)/3 := by
  obtain ⟨Y,_,g⟩ := w.equations t ht
  have d := necessary u w.motion ht g h
  exact (defect_eq_zero h.positive n).mp
    ((mul_eq_zero.mp d).resolve_left (mul_ne_zero pm (sub_ne_zero.mpr pq)))

end Jump

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
