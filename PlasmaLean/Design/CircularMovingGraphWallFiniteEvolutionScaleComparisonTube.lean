/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleComparisonPressure

/-! # Uniform first order magnetic comparison on a compact subregion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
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
namespace Nonlinear

namespace Evolution

open Material WallVacuum
namespace Scale
namespace Comparison

variable {τ b : ℝ} (w : Device τ b) {ρ σ ε η k L T t s : ℝ} (pl : 0 < L)
    {P : ℝ → Space ≃ₜ Space} {K : Set Space} {x : Space}

variable {w} {D : Set Space}

def profile (w : Device τ b) (y : ℝ × Space) :=
  y.1⁻¹ ^ 2 • w.v.field w.H (y.1⁻¹ • y.2)

def valid (w : Device τ b) :=
  {y : ℝ × Space | y.1 ∈ Icc (1/2:ℝ) 2 ∧ y.1⁻¹ • y.2 ∈ core w.v.R w.v.z}

theorem Window.tube (d : Window w D) :
    ∃ δ > (0:ℝ), closedBall (1:ℝ) δ ×ˢ closure D ⊆ valid w := by
  have f : ({1} : Set ℝ) ×ˢ closure D ⊆ interior (valid w) := by
    rintro ⟨r,x⟩ ⟨hr,hx⟩
    obtain rfl := mem_singleton_iff.mp hr
    have c : ContinuousAt (fun y : ℝ × Space => y.1⁻¹ • y.2) (1,x) :=
      (continuousAt_fst.inv₀ (by norm_num)).smul continuousAt_snd
    have g : (1:ℝ)⁻¹ • x ∈ core w.v.R w.v.z := by simpa using d.cover hx
    apply mem_interior_iff_mem_nhds.mpr
    have j : Icc (1/2:ℝ) 2 ∈ 𝓝 ((1,x) : ℝ × Space).1 :=
      Icc_mem_nhds (by norm_num) (by norm_num)
    have jj : ∀ᶠ y : ℝ × Space in 𝓝 (1,x), y.1 ∈ Icc (1/2:ℝ) 2 :=
      ((continuous_fst : Continuous (@Prod.fst ℝ Space)).tendsto (1,x)).eventually j
    exact jj.and (c.eventually (w.v.dom.oi.mem_nhds g))
  obtain ⟨U,V,o,_,m,n,b⟩ := generalized_tube_lemma isCompact_singleton d.compact
    isOpen_interior f
  obtain ⟨δ,p,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (m (mem_singleton _)))
  exact ⟨δ,p,(prod_mono h n).trans (b.trans interior_subset)⟩

theorem profile_regular {y : ℝ × Space} (h : y ∈ valid w) :
    ContDiffAt ℝ 2 (profile w) y := by
  have p : 0 < y.1 := lt_of_lt_of_le (by norm_num) h.1.1
  have g : ContDiffAt ℝ 2 (fun z : ℝ × Space => z.1⁻¹) y :=
    contDiffAt_fst.inv p.ne'
  have b := w.vac.contDiffOn.contDiffAt (w.v.dom.oi.mem_nhds h.2)
  exact (g.pow 2).smul (b.comp y (g.smul contDiffAt_snd))

end Comparison
end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
