/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftUniformFields

/-! # Uniform material stability on a common interval -/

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

namespace Drift
open Interior

variable {Ω D E : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space}

variable {φ : Space → ℝ} {c : Space} {T : ℝ}

open Hyperbolic Interior

variable {Z : ℝ → Profile MHD.Index} {ε : ℝ}

/-- Comparison at equal material labels. The first four estimates hold
for all labels, including the two sides of the moving interface. The
last identity is exact for every core field. -/
structure RestBound (D : Set Space) (B : Space → Space) (P : ℝ → Space ≃ₜ Space)
    (I : Set ℝ) (ε : ℝ) : Prop where
  speed : ∀ t ∈ I, ∀ x, ‖Material.velocity P t x‖ < ε
  displacement : ∀ t ∈ I, ∀ x, ‖P t x - x‖ < ε
  density : ∀ t ∈ I, ∀ x, |Nonlinear.density (P t) (P t x) - 1| < ε
  magnetic : ∀ t ∈ I, ∀ x, ‖pushField (P t) B (P t x) - B x‖ < ε
  core : ∀ t ∈ I, ∀ x ∈ closure D, ∀ F, pushField (P t) F (P t x) = F x

theorem Cut.in_shell (d : Cut φ D E) (a : x ∈ band φ (1/8) (7/8)) : x ∈ E \ D := by
  have b := d.shell_band (show x ∈ {x | φ x ∈ Icc (1/10) (9/10)} from
    ⟨by linarith only [a.1],by linarith only [a.2]⟩)
  exact ⟨b.1,fun k => b.2 (subset_closure k)⟩

theorem Cut.velocity_window (d : Cut φ D E) (o : 0 < T) (s : Side (E \ D) B)
    (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {c : Space} {P : ℝ → Space ≃ₜ Space} {Z : ℝ → Profile MHD.Index},
      Realization φ c (Icc 0 T) B P (MHD.N Z) (MHD.U Z) (MHD.G Z) →
      Near φ B Z (Icc 0 T) δ → ‖c‖ ≤ δ → RestBound D B P (Icc 0 T) ε := by
  obtain ⟨η,p,u⟩ := Metric.uniformContinuousOn_iff.mp
    (s.cp.uniformContinuousOn_of_continuous s.cont) _ (half_pos e)
  let δ := min (ε/8) (min ε η / (4*T))
  have y : 0 < δ := by dsimp only [δ]; positivity
  have g : δ ≤ ε/8 := min_le_left _ _
  have m : 2*δ*T < min ε η := by
    have k := (le_div_iff₀ (by positivity : 0 < 4*T)).mp
      (show δ ≤ min ε η / (4*T) from min_le_right _ _)
    linarith only [k,lt_min e p]
  refine ⟨δ,y,?_⟩
  intro c P Z h z a
  have b (t) (ht : t ∈ Icc 0 T) := h.speed z a ht
  have w (t) (ht : t ∈ Icc 0 T) (x : Space) : ‖P t x - x‖ < min ε η := by
    have j := label_displacement_le (h.slice _ ht).regular h.start (convex_Icc _ _)
      (left_mem_Icc.mpr o.le) ht (fun r hr => b r hr x)
    rw [abs_of_nonneg ht.1] at j
    exact (j.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))).trans_lt m
  refine ⟨fun t ht x => (b t ht x).trans_lt (by linarith only [e,g]),
    fun t ht x => (lt_min_iff.mp (w t ht x)).1,?_,?_,?_⟩
  · intro t ht x
    by_cases i : x ∈ transition φ
    · have j := (h.slice t ht).image_transition (mem_image_of_mem _ i)
      rw [h.density t ht j]
      exact (z.read y.le ht (testing_sub _ j)).2.1.trans_lt (by linarith)
    rw [((h.slice t ht).unchanged d i B).1,sub_self,abs_zero]
    exact e
  · intro t ht x
    by_cases i : x ∈ transition φ
    · have j := (h.slice t ht).image_transition (mem_image_of_mem _ i)
      rw [h.magnetic t ht j]
      have l := testing_sub _ j
      have v : x ∈ band φ (1/8) (7/8) :=
        ⟨by linarith only [i.1],by linarith only [i.2]⟩
      have hB := u _ (subset_closure (d.in_shell l)) _ (subset_closure (d.in_shell v))
        (by rw [dist_eq_norm]; exact (lt_min_iff.mp (w t ht x)).2)
      rw [dist_eq_norm] at hB
      exact lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (B (P t x)) _)
        (by linarith only [hB,(z.read y.le ht l).2.2,g,e])
    rw [((h.slice t ht).unchanged d i B).2,sub_self,norm_zero]
    exact e
  intro t ht x hx F
  have k : x ∉ transition φ := by
    intro i
    have v : φ x = 1 := d.core hx
    linarith only [v,i.2]
  exact ((h.slice t ht).unchanged d k F).2

end Drift

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
