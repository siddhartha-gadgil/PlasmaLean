/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltCombined
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltInitialRay

/-! # Light-cone balance with an auxiliary phase weight -/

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
    {A L C U V₀ H S J t : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {φ : Ray → Weight}

theorem augmented (r : Pulse a h m pm k p D δ R x₀ u₀ u f) (aux : Family φ) (e : Smooth b) (cc : ∀ i, Continuous (c i)) (ck : ContDiff ℝ 1 K)
    (ht : t ∈ Icc 0 T) (w : Ray) :
    let ψ := rayTest K t w (multiplier m b w)
    let W := work m q (E k p u) (B k p D u) K t w c (multiplier m b w)
    (∫ s in (0:ℝ)..t, moment (light K t w c b) s (f s) + moment (φ w) s (f s)) -
      (∫ s in (0:ℝ)..t, moment (light K t w 0 (tangential m b)) s (f s)) =
      (∫ s in (0:ℝ)..t, moment W s (f s) + moment (φ w) s (f s) - moment ψ s (a.net h δ s (f s))) -
        moment ψ 0 x₀ := by
  intro ψ W
  have cs : ∀ i, ContDiff ℝ 1 (ψ i) := ray_smooth ck t w (normal_slot pm e w)
  have i := (along (stopped_moments r (light_family e cc ck t)) ht w).add
    (along (stopped_moments r aux) ht w)
  have j := along (stopped_moments r (light_family (c := 0) (tangential_smooth pm e)
    (fun _ => continuous_const) ck t)) ht w
  obtain ⟨g,d,cg,cd,bg⟩ := r.rates cs
  have l := r.test_identity cs ht
  have z : moment ψ t (f t) = 0 := by simp [ψ,moment,eval,rayTest]
  have sub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  rw [z,← intervalIntegral.integral_congr (g := fun v => moment ψ v (a.net h δ v (f v)))
    (f := g) (fun _ hv => (bg _ (sub hv)).1),
    ← intervalIntegral.integral_congr (f := d) (g := fun v =>
      moment (stream m q (E k p u) (B k p D u) ψ) v (f v))
      (fun _ hv => (bg _ (sub hv)).2)] at l
  have y : (∫ s in (0:ℝ)..t, moment W s (f s) + moment (φ w) s (f s) - moment ψ s (a.net h δ s (f s))) =
      ∫ s in (0:ℝ)..t, moment (light K t w c b) s (f s) + moment (φ w) s (f s) -
        moment (light K t w 0 (tangential m b)) s (f s) - d s - g s := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [(bg _ (sub hs)).1,(bg _ (sub hs)).2,← point_balance r e cc ck t w (sub hs)]
    ring
  erw [y,intervalIntegral.integral_sub ((i.sub j).sub (cd.intervalIntegrable _ _))
    (cg.intervalIntegrable _ _),intervalIntegral.integral_sub (i.sub j) (cd.intervalIntegrable _ _),
    intervalIntegral.integral_sub i j]
  linarith



end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
