/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltImpulseCost
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltSeparation

/-! # Recover the original light-cone estimate uniformly in the angular parameters -/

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

def innerCost (S C ρ A X U : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  lowCost S C ρ q * (initialCost A X U + X * U * U)

def outerCost (S J B Y V₀ : ℝ) (q : Fin 6 → ℝ) : ℝ :=
  (tailCost S J B q + 1) * (V₀ + Y + Y * V₀)

theorem inner_nonneg (S C ρ A : ℝ) (q : Fin 6 → ℝ) (px : 0 ≤ X) (pu : 0 ≤ U) :
    0 ≤ innerCost S C ρ A X U q := by
  have := lowCost_nonneg S C ρ q
  unfold innerCost initialCost
  positivity

theorem outer_nonneg (S J : ℝ) (q : Fin 6 → ℝ) (pb : 0 ≤ B₀) (py : 0 ≤ Y) (pv : 0 ≤ V₀) :
    0 ≤ outerCost S J B₀ Y V₀ q :=
  mul_nonneg (tail_nonneg pb _ _ _) (by positivity)

theorem Control.recover (h : Control m b rate A L S U V₀ δ g d η θ)
    (e : Smooth b) (cc : ∀ i, Continuous (c i)) (v : 0 ≤ V₀)
    (x : Radius m b c A X) (y : Radius m b c L Y) (la : A ≤ L)
    (cap : Budget r C H A L S J) (pb : 0 ≤ B₀) (src : SupportsTail G ρ B₀)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    (ht : t ∈ Icc 0 T) (sm : ∀ s ∈ Icc 0 t, scan A f K s ≤ z) :
    |∫ s in (0:ℝ)..t, ∫ w : Ray, moment (light K t w c b) s (f s) ∂sphereLaw| ≤
      innerCost S C ρ A X U q * (1 + ∫ s in (0:ℝ)..t, size k p u H s) +
      outerCost S J B₀ Y V₀ q * z := by
  rw [impulse_eq r e cc (g:=g) h.smooth ck ht]
  have j := h.initial_majorant v x y
  have a := (h.first pm e cc v x y ck.continuous t).cone j cap src ck hk nk la ht
  have d := h.impulse_bound x y la cap pb src ck hk nk ht sm
  refine (abs_sub ..).trans ((add_le_add a d).trans ?_)
  have h₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sm t ⟨ht.1,le_rfl⟩) (tail_nonneg pb S J q)) j.nonneg
  unfold innerCost outerCost
  linarith only [h₀]


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
