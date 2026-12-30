/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltWhole

/-! # Uniform Maxwell cone estimates with arbitrary inverse-cube angular strengths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

open Tail

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {A L C U V₀ H S J t X Y ξ : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {g : Kernel} {η θ : ℝ → ℝ}

variable {B₀ z : ℝ}

open Real

theorem split_law (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (a : Admits m b) (C H S ρ A : ℝ) (pa : 1 ≤ A) :
    SplitLaw pm q b c A C H S ρ := by
  obtain ⟨U,pu,cost⟩ := a A |S| pa (abs_nonneg _)
  obtain ⟨X,x⟩ := radius_exists pm e cc A
  have px := inner_nonneg |S| C ρ A q (zero_le_one.trans x.one) pu
  refine ⟨|1/(4*π)| * (innerCost |S| C ρ A X U q + 1),by positivity,?_⟩
  intro L la G J
  obtain ⟨V₀,pv,g⟩ := cost L
  obtain ⟨Y,y⟩ := radius_exists pm e cc L
  obtain ⟨B,pb,src⟩ := source_uniform G ρ
  let Z := outerCost |S| J B Y V₀ q
  have pz : 0 ≤ Z := outer_nonneg |S| J q pb (zero_le_one.trans y.one) pv
  refine ⟨1/(Z+1),by positivity,?_⟩
  intro α ha
  obtain ⟨δ₀,p₀,g,d,η,θ,control⟩ := g ha
  refine ⟨δ₀,p₀,?_⟩
  intro rate law h T M N P R δ a k p D x₀ u₀ u f r small cap K ck hk nk t ht sm
  subst rate
  have z := (control δ ⟨cap.caps.step,small⟩).recover e cc pv x y la
    (enlarge_time cap) pb src ck hk nk ht sm
  have l : Z * (1/(Z+1)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity : 0 < Z+1)).mpr (le_add_of_nonneg_right zero_le_one)
  have pos := size_integral k p u H ht.1
  rw [abs_mul,mul_assoc,← mul_add]
  refine mul_le_mul_of_nonneg_left (z.trans ?_) (abs_nonneg _)
  unfold Z at l
  linarith only [pos,l]

theorem supplies : Supplies := by
  intro m pm q b c e cc admit C H S ρ
  exact ⟨whole pm q e cc admit C H S ρ,split_law pm q e cc admit C H S ρ⟩


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
