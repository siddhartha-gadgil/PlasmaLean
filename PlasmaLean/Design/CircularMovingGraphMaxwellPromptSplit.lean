/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellPromptResponse

/-! # Separating the regular volume contribution from the two interface terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open MaxwellGroup MaxwellGroup.Kirchhoff
open scoped RealInnerProductSpace ContDiff Interval

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open PolynomialField Vacuum Design.RationalStellarator Stress
open CoilControl.Newton Sheet
namespace Prompt

/-- Smooth compact measurements on a fixed bounded region. The last
condition is a local convergence statement away from the sheets. -/
structure Tests (A : ℝ → Space → Space) : Prop where
  smooth : ∀ t : ℝ, 0 < t → ContDiff ℝ ∞ (A t)
  compact : ∀ t : ℝ, 0 < t → HasCompactSupport (A t)
  control : ∃ R M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ x,
    ‖A t x‖ ≤ M ∧ (R ≤ ‖x‖ → A t x = 0)
  regular : ∀ᵐ x, ∀ v : Space,
    Tendsto (fun t : ℝ => A t (x - t • v) - A t (x + t • v)) (𝓝[>] 0) (𝓝 0)

theorem short_time : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t pt lt
  exact ⟨pt,le_of_lt lt⟩

variable {B : Space → Space} {A : ℝ → Space → Space} {F G : Map3}
  {J N : Ray → Map3}

/-- The bulk portion cancels in the limit by antipodal symmetry. -/
def bulk (B : Space → Space) (A : ℝ → Space → Space) (t s : ℝ) (θ : Ray) (x : Space) :=
  ⟪fderiv ℝ B x (θ:Space),A t (x - (s*t) • (θ:Space))⟫

def single (F : Map3) (J : Ray → Map3) (A : ℝ → Space → Space)
    (t s : ℝ) (θ : Ray) :=
  surface F (J θ) (fun x => A t (x - (s*t) • (θ:Space)))

theorem split (a : Tests A) (m : MemLp B 2 volume) (g : Gradients B F G J N)
    {t : ℝ} (p : 0 < t) (s : ℝ) (θ : Ray) :
    Integrable (bulk B A t s θ) ∧
    slope B (A t) (s*t) θ = single G N A t s θ + single F J A t s θ -
      ∫ x, bulk B A t s θ x := by
  have c : ContDiff ℝ 1 (A t) := (a.smooth t p).of_le (by simp)
  have i := (detector_int c (a.compact t p) m (s*t) θ).2
  have z := g.shift θ c (a.compact t p) ((s*t) • (θ:Space))
  have b : Integrable (bulk B A t s θ) := by
    apply (z.1.sub i).congr
    filter_upwards with x
    simp [bulk,derivative]
  refine ⟨b,eq_sub_iff_add_eq.mpr ?_⟩
  rw [slope,← integral_add i b]
  exact z.2

end Prompt
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
