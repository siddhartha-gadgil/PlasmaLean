/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedTranslation

/-! # Compact geometry of local launch values -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

open Mollifier
variable {τ β : ℝ} {v : Device τ β} {u : Traces v} (J : Gaps u)
    {M : ℝ} {w Λ : ℕ → ℝ} {b : ℕ → Space}

/-- The four local averages determining the scalar pressure. -/
abbrev Means := ℝ × ℝ × ℝ × ℝ

def means (w Λ : ℝ) (x : Space) : Means :=
  (fraction w (expand Λ (outsideRegion v)) x, fraction w (expand Λ (inside v)) x,
   scalar w (fun y => J.F (Λ⁻¹ • y)) x,scalar w (fun y => J.G (Λ⁻¹ • y)) x)

def blend (m : Means) :=
  32*m.2.1 + 28.8*(m.1-m.2.1) +
    (m.2.1*(1-m.2.1)*m.2.2.1+m.1*(1-m.1)*m.2.2.2)/2

theorem pressure_eq (w Λ : ℝ) (S : Space → Space →ₗ[ℝ] Space) (x : Space) :
    (J.state w Λ S).pressure x = blend (means J w Λ x) := rfl

theorem scale_eq (w Λ : ℝ) (S : Space → Space →ₗ[ℝ] Space) (x : Space) :
    (J.state w Λ S).scale x = cold (means J w Λ x).1 := rfl

theorem bounded :
    ∃ M : ℝ, 0 < M ∧ ∀ Λ : ℝ, Extension M (fun y => J.F (Λ⁻¹ • y)) ∧
      Extension M (fun y => J.G (Λ⁻¹ • y)) := by
  obtain ⟨A,p,f⟩ := J.first.uniform
  obtain ⟨B,_,g⟩ := J.last.uniform
  have h := f _ (le_max_left A B)
  have j := g _ (le_max_right A B)
  refine ⟨max A B,p.trans_le (le_max_left _ _),?_⟩
  intro Λ
  have c : Continuous (fun y : Space => Λ⁻¹ • y) := by fun_prop
  exact ⟨⟨h.continuous.comp c,fun _ => h.range _⟩,⟨j.continuous.comp c,fun _ => j.range _⟩⟩

theorem pressure_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ}, 0 < w → ∀ Λ : ℝ, ∀ x : Space,
      blend (means J w Λ x) ∈ Icc 0 (C*(means J w Λ x).1) := by
  obtain ⟨M,p,e⟩ := bounded J
  refine ⟨max 32 28.8 + M,by positivity,?_⟩
  intro w pw Λ x
  have j := trial_bound (a:=32) (b:=28.8) (preimage_mono
    (f:=fun y : Space => Λ⁻¹ • y) v.v.dom.nested) (e Λ).1 (e Λ).2 pw x
  exact ⟨(mul_nonneg (by norm_num) (Mollifier.range pw _ _).1).trans j.1,j.2⟩

theorem pressure_scale {w Λ : ℝ} (pl : 0 < Λ) (x : Space) :
    blend (means J w Λ x) = J.pressure (w/Λ) (Λ⁻¹ • x) := by
  have e := trial_expand pl (w/Λ) 32 28.8 J.F J.G
    v.v.dom.oi.measurableSet v.v.dom.oo.measurableSet x
  rw [mul_div_cancel₀ _ pl.ne'] at e
  exact e

theorem means_subseq (pw : ∀ n, 0 < w n) (Λ : ℕ → ℝ) (b : ℕ → Space) :
    ∃ m : Means, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n => means J (w (σ n)) (Λ (σ n)) (b (σ n))) atTop (𝓝 m) := by
  obtain ⟨M,_,e⟩ := bounded J
  let U := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) M ×ˢ Icc (0:ℝ) M
  have c : IsCompact U := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨m,_,s,k,h⟩ := c.tendsto_subseq
    (fun n => show means J (w n) (Λ n) (b n) ∈ U from ⟨Mollifier.range (pw n) _ _,
      Mollifier.range (pw n) _ _,(e _).1.bounds (pw n) _,(e _).2.bounds (pw n) _⟩)
  exact ⟨m,s,k,h⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
