/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedMoments

/-! # Changing the order of time and angle on a stopped pulse -/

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

variable {m : Fin 6 → ℝ} {b : Symbol} {c : Profile} {K : Space → ℝ}

theorem light_family (cb : Smooth b) (cc : ∀ i, Continuous (c i)) (ck : ContDiff ℝ 1 K)
    (t : ℝ) : Family (fun w => light K t w c b) := by
  intro i
  have d : Continuous (fun x : Ray × ℝ × Point => t - x.2.1) :=
    continuous_const.sub continuous_snd.fst
  have w : Continuous (fun x : Ray × ℝ × Point => (x.1:Space)) :=
    continuous_subtypeVal.comp continuous_fst
  have u := continuous_snd.snd.fst.sub (d.smul w)
  exact ((ck.continuous.comp u).mul ((cc i).comp continuous_snd.snd.snd)).add
    (d.mul (((ck.continuous_fderiv one_ne_zero).comp u).clm_apply
      ((cb i).continuous.comp (w.prodMk continuous_snd.snd.snd))))

theorem tangential_smooth (pm : ∀ i, 0 < m i) (e : Smooth b) : Smooth (tangential m b) := by
  intro i
  exact (tangent_smooth pm e i).comp (contDiff_snd.prodMk contDiff_fst)

section
variable {T : ℝ} {F : Ray → ℝ → ℝ}

theorem interchange (ct : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun w => ∫ s in (0:ℝ)..t, F w s) sphereLaw ∧
    (∫ s in (0:ℝ)..t, ∫ w, F w s ∂sphereLaw) =
      ∫ w, (∫ s in (0:ℝ)..t, F w s) ∂sphereLaw := by
  have i : Integrable (Function.uncurry F) (sphereLaw.prod (volume.restrict (Icc 0 t))) := by
    have a := Measure.prod_restrict (μ := sphereLaw) (ν := volume) univ (Icc 0 t)
    rw [Measure.restrict_univ] at a
    rw [a]
    exact (ct.mono (prod_mono Subset.rfl (Icc_subset_Icc_right ht.2))).integrableOn_compact
      (isCompact_univ.prod isCompact_Icc)
  simp_rw [intervalIntegral.integral_of_le ht.1,← integral_Icc_eq_integral_Ioc]
  exact ⟨i.integral_prod_left,(integral_integral_swap (f := F) i).symm⟩

theorem along (ct : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (w : Ray) : IntervalIntegrable (F w) volume 0 t := by
  have u : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  exact (ct.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun s : ℝ => (w,s)) (uIcc 0 t) (univ ×ˢ Icc 0 T)
      from fun _ h => ⟨mem_univ _,u h⟩)).intervalIntegrable
end

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


include r in
theorem stopped_moments {φ : Ray → Weight} (e : Family φ) :
    ContinuousOn (Function.uncurry (fun w s => moment (φ w) s (f s))) (univ ×ˢ Icc 0 T) := by
  obtain ⟨C,cp,s⟩ := r.support
  exact e.moments r.evolution.equation.cont cp
    (fun x hx => (s x hx).mono (fun _ j l => (j l).1))

end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
