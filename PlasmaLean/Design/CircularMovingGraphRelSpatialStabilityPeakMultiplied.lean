/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPair

/-! # A scalar translation estimate for the force contribution -/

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

variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


theorem work_cont (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (ck : ContDiff ℝ 1 K)
    (D H : Flight.Field) (t : ℝ) (w : Ray) (i : Fin 6) :
    Continuous (work m q D H K t w c (multiplier m b w) i) := by
  have l := (light_family e cc ck t).fixed w i
  have d := (light_family (c:=0) (tangential_smooth pm e) (fun _ => continuous_const) ck t).fixed w i
  have g := stream_continuous pm q D H
    (ray_smooth (a := multiplier m b w) ck t w (normal_slot pm e w)) i
  exact ((l.sub d).sub g).congr (fun z => decomposition pm q D H e c ck t w i z)

theorem work_pair (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (cc : ∀ i, Continuous (c i)) (C L S J : ℝ) :
    ∃ W ≥ 0, ∀ {X : ℝ} {F : Space × ℝ → ℝ} {T ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
      {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
      {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
      {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
      ∀ {K K' : Space → ℝ} {y : Space}, ContDiff ℝ 1 K → HasCompactSupport K →
      ContDiff ℝ 1 K' → (∀ z, K' (z+y) = K z) →
      ∀ t s, s ∈ Icc 0 T → |t-s| ≤ S → ∀ w : Ray,
      Control F X →
      Compared A (E k p u) (B k p D u) y s (f s) (fun x => F (x,s)) →
      let φ := fun K => work m q (E k p u) (B k p D u) K t w c (multiplier m b w)
      |moment (φ K') s (f s) - moment (φ K) s (f s)| ≤
        W * sensor K F ((t-s) • (w:Space)) s := by
  obtain ⟨U,pu,diff⟩ := work_shift pm q e cc L S
  obtain ⟨V,pv,bnd⟩ := Tail.work_bound pm q e cc L S
  refine ⟨V*|J| + countCeiling L C * U,by have := count_nonneg L C; positivity,?_⟩
  intro X F T ρ M N P R δ d G a k p D x₀ u₀ u f r cap K K' y ck hk ck' eq t s hs st w law pair
  obtain ⟨Y,cp,sup⟩ := r.support
  have off := (sup _ hs).mono fun _ j l => (j l).1
  refine law.moments pair ((r.evolution.box s hs).mono (cap.caps.phase s hs))
    (cap.caps.support s hs) (ck.continuous.integrable_of_hasCompactSupport hk) _
    (by positivity) pu (moment_int (work_cont pm q e cc ck _ _ _ _) cp off)
    (moment_int (work_cont pm q e cc ck' _ _ _ _) cp off)
    ?_ (diff _ _ _ _ _ eq _ _ st w)
  intro x z hz
  have b := bnd K' k p u cap.caps.winding _ _ st w (x+y,z) hz
  simp only [show x+y-(t-s) • (w:Space) = x-(t-s) • (w:Space)+y by abel,eq] at b
  exact b.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((cap.fixed _ hs).trans (le_abs_self _)) pv) (abs_nonneg _))

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
