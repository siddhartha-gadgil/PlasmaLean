/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltZeroScan
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRecover

/-! # Cone estimate on the full momentum ball without a rate ceiling -/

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

theorem enlarge_time (cap : Budget r C H A L S J) : Budget r C H A L |S| J :=
  ⟨{ cap.caps with time := cap.caps.time.trans (le_abs_self _) },
    cap.threshold,cap.initial,cap.fixed⟩

theorem whole (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (a : Admits m b) (C H S ρ L : ℝ) :
    Whole pm q b c L C H S ρ := by
  let A := max 1 L
  obtain ⟨U,pu,cost⟩ := a A |S| (le_max_left _ _) (abs_nonneg _)
  obtain ⟨V₀,pv,g⟩ := cost A
  obtain ⟨X,x⟩ := radius_exists pm e cc A
  have px := inner_nonneg |S| C ρ A q (zero_le_one.trans x.one) pu
  refine ⟨|1/(4*π)| * innerCost |S| C ρ A X U q,by positivity,?_⟩
  intro α ha
  obtain ⟨δ₀,p₀,g,d,η,θ,control⟩ := g ha
  refine ⟨δ₀,p₀,?_⟩
  intro rate law h T M N P R δ G a k p D x₀ u₀ u f r small cap K ck hk nk t ht
  subst rate
  obtain ⟨B,pb,src⟩ := source_uniform G ρ
  obtain ⟨J,j⟩ := budget_at_cap cap (show L ≤ A from le_max_right _ _)
  have z := (control δ ⟨cap.step,small⟩).recover e cc pv x x le_rfl
    (enlarge_time j) pb src ck hk nk ht
    (fun _ s => zero_scan r cap (le_max_right 1 _) ck.continuous hk
      (Icc_subset_Icc_right ht.2 s))
  rw [mul_zero,add_zero] at z
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left z (abs_nonneg _)).trans_eq (by ring)


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
