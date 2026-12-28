/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakNeighbor

/-! # From local compactness in moving frames to a uniform path budget -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {τ β R₀ : ℝ} {V : Atlas} {Z : ℝ × Space → ℝ} {x z : Space}
    {v : ℝ≥0} {γ : ℝ → Space}
variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


theorem translated (m : Integrable V) {η : ℝ} (pe : 0 < η) :
    ∃ d₀ > 0, ∀ {D H : Flight.Field} {f : ℝ → Total}
      {v : ℝ≥0} {γ : ℝ → Space}, LipschitzWith v γ → v < 1 →
      ∀ {A β τ : ℝ} {Z : ℝ × Space → ℝ}, 0 ≤ τ →
        Fits D H f (γ 0) A β τ V Z → (∫ z, Z z) ≤ d₀ →
        ∃ y : Space, ‖y‖ ≤ 1 ∧ (∫ z, shiftCost V Z y z) ≤ η ∧
          PathCap.cost D τ (fun t => γ t+y) ≤ τ*β+1 := by
  obtain ⟨r,b,e⟩ := uniform_translation m pe
  have g := ENNReal.toReal_pos ((measure_ball_pos volume (0:Space) b.1).ne')
    measure_ball_lt_top.ne
  change 0 < volume.real (ball (0:Space) r) at g
  refine ⟨min (η/8) (volume.real (ball (0:Space) r)/2),by positivity,?_⟩
  intro D H f v γ h l A β τ Z pt a tiny
  obtain ⟨y,hy,j⟩ := a.neighbor h l pt b.2
    (lt_of_le_of_lt (tiny.trans (min_le_right _ _)) (half_lt_self g))
  exact ⟨y,(mem_ball_zero_iff.mp hy).le.trans b.2,e y hy a.error
    (tiny.trans (min_le_left _ _)),j⟩

/-- Every sequence of translations has a subsequence with a single
integrable local reference carrying a common electric and momentum bound. -/
def Resolved (D H : ℕ → Flight.Field) (f : ℕ → ℝ → Total) (τ A β : ℝ) :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : ℕ → Space, ∃ V : Atlas, Integrable V ∧
    ∀ d₀ > 0, ∃ᶠ n in atTop, ∃ Z, Fits (D (φ n)) (H (φ n)) (f (φ n)) (x n) A β τ V Z ∧
      (∫ z, Z z) ≤ d₀

theorem Resolved.nearby {T M N P R δ : ℕ → ℝ}
    {a : ∀ n, Source q (T n) ρ (M n) (N n) (P n) G}
    {k : ℕ → MaxwellGroup.Kernel} {p : ∀ n, 0 ≤ T n} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State}
    {u : ∀ n, History (T n)} {f : ℕ → ℝ → Total}
    {r : ∀ n, Pulse (a n) h m pm (k n) (p n) (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n)}
    (resolved : Resolved (fun n => E (k n) (p n) (u n))
      (fun n => B (k n) (p n) (D n) (u n)) f τ A β)
    (price : ∀ᶠ n in atTop, Tail.Budget (r n) C d A L S J)
    (pt : 0 ≤ τ) (le : ∀ᶠ n in atTop, τ ≤ T n) (slow : v < 1)
    {η : ℝ} (pe : 0 < η) :
    ∀ᶠ n in atTop, Nearby (r n) A (padding L C J) τ v η (τ*β+1) := by
  by_contra! bad
  obtain ⟨φ,mono,h⟩ := extraction_of_frequently_atTop bad
  unfold Nearby at h
  push Not at h
  choose γ g fail using h
  obtain ⟨V,m,c⟩ := resolved φ mono (fun n => γ n 0)
  obtain ⟨d₀,p₀,w⟩ := translated m pe
  obtain ⟨n,⟨Z,j,tiny⟩,b,l⟩ := ((c d₀ p₀).and_eventually
    (mono.tendsto_atTop.eventually (price.and le))).exists
  obtain ⟨y,small,q,u⟩ := w (g n) slow pt j tiny
  have a := wrap_bulk (shift_integral m j.error y).1 (shift_meas j.measurable j.meas y)
    (shift_pos j.pos V y) (padding_pos L C J) (γ n 0) τ
  exact (fail n y _ (j.cover b l small) (a.trans q)).not_ge u

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
