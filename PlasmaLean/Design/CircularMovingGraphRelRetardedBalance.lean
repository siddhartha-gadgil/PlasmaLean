/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedInterchange

/-! # The integrated light-cone identity before averaging over directions -/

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

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {b : Symbol} {c : Profile} {K : Space → ℝ} {t : ℝ}

theorem stream_continuous (pos : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (D B : Field)
    {φ : Weight} (c : ∀ i, ContDiff ℝ 1 (φ i)) (i : Fin 6) :
    Continuous (stream m q D B φ i) := by
    have d := D.cont.comp (show Continuous (fun z : ℝ × Point => (z.1,z.2.1)) by fun_prop)
    have b := B.cont.comp (show Continuous (fun z : ℝ × Point => (z.1,z.2.1)) by fun_prop)
    have v := (V_smooth (pos i)).continuous.comp
      (show Continuous (fun z : ℝ × Point => z.2.2) by fun_prop)
    exact ((c i).continuous_fderiv one_ne_zero).clm_apply (continuous_const.prodMk
      (v.prodMk ((d.add (continuous_cross.comp (v.prodMk b))).const_smul (q i))))

include r

theorem point_balance (e : Smooth b) (cc : ∀ i, Continuous (c i)) (ck : ContDiff ℝ 1 K)
    (t : ℝ) (w : Ray) {s : ℝ} (hs : s ∈ Icc 0 T) :
    moment (light K t w c b) s (f s) - moment (light K t w 0 (tangential m b)) s (f s) -
        moment (stream m q (E k p u) (B k p D u) (rayTest K t w (multiplier m b w))) s (f s)
      = moment (work m q (E k p u) (B k p D u) K t w c (multiplier m b w)) s (f s) := by
  obtain ⟨C,cp,sup⟩ := r.support
  have off := (sup _ hs).mono fun _ j l => (j l).1
  have i := moment_int ((light_family e cc ck t).fixed w) cp off
  have j := moment_int ((light_family (c := 0) (tangential_smooth pm e)
    (fun _ => continuous_const) ck t).fixed w) cp off
  have v := moment_int (stream_continuous pm q (E k p u) (B k p D u)
    (ray_smooth (a := multiplier m b w) ck t w (normal_slot pm e w))) cp off
  unfold moment
  erw [← integral_sub i j,← integral_sub (i.sub j) v]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply,eval,← mul_sub,decomposition pm q (E k p u) (B k p D u) e c ck]

theorem balance (e : Smooth b) (cc : ∀ i, Continuous (c i)) (ck : ContDiff ℝ 1 K)
    (ht : t ∈ Icc 0 T) (w : Ray) :
    let ψ := rayTest K t w (multiplier m b w)
    let W := work m q (E k p u) (B k p D u) K t w c (multiplier m b w)
    (∫ s in (0:ℝ)..t, moment (light K t w c b) s (f s)) -
      (∫ s in (0:ℝ)..t, moment (light K t w 0 (tangential m b)) s (f s)) =
      (∫ s in (0:ℝ)..t, moment W s (f s) - moment ψ s (a.net h δ s (f s))) -
        moment ψ 0 x₀ := by
  intro ψ W
  have cs : ∀ i, ContDiff ℝ 1 (ψ i) := ray_smooth ck t w (normal_slot pm e w)
  have i := along (stopped_moments r (light_family e cc ck t)) ht w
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
  have y : (∫ s in (0:ℝ)..t, moment W s (f s) - moment ψ s (a.net h δ s (f s))) =
      ∫ s in (0:ℝ)..t, moment (light K t w c b) s (f s) -
        moment (light K t w 0 (tangential m b)) s (f s) - d s - g s := by
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [(bg _ (sub hs)).1,(bg _ (sub hs)).2,point_balance r e cc ck t w (sub hs)]
  erw [y,intervalIntegral.integral_sub ((i.sub j).sub (cd.intervalIntegrable _ _))
    (cg.intervalIntegrable _ _),intervalIntegral.integral_sub (i.sub j) (cd.intervalIntegrable _ _),
    intervalIntegral.integral_sub i j]
  linarith

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
