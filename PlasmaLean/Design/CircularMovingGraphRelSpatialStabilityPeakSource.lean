/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMultiplied
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPassage

/-! # Uniform price of collisions and reactions in the retarded formula -/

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


theorem source_price (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (e : Smooth b)
    (h : ∀ i, Measurable (rate i)) (pa : 1 ≤ A) (sg : Sample.Singular A rate)
    (C S ρ : ℝ) :
    ∃ X ≥ 0, ∀ L ≥ A, Sample.Singular L rate → ∀ (G : ℝ → Cell → Cell),
      ∃ B ≥ 0, ∀ {T M N P R δ d J : ℝ} {a : Source q T ρ M N P G}
        {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field} {x₀ : Total}
        {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
        {r : Pulse a h m pm k p D δ R x₀ u₀ u f}, Tail.Budget r C d A L S J →
        ∀ {K : Space → ℝ}, ContDiff ℝ 1 K → HasCompactSupport K →
        (∫ x, |K x|) ≤ 1 → ∀ t s, s ∈ Icc 0 T → |t-s| ≤ S → ∀ w : Ray,
        |moment (rayTest K t w (multiplier m b w)) s (a.net h δ s (f s))| ≤
          X + B * pass A f K t w s := by
  obtain ⟨Y,py,y⟩ := Tail.ray_uniform pm e (C + |ρ| * C) A S
  obtain ⟨Z,pz,z⟩ := Tail.angular_uniform pm e h pa sg C S
  refine ⟨Y+Z,by positivity,?_⟩
  intro L la sl G
  obtain ⟨B₀,p₀,j⟩ := source_uniform G ρ
  obtain ⟨Y₁,py₁,y₁⟩ := y L
  obtain ⟨Z₁,pz₁,z₁⟩ := z L la sl
  refine ⟨Y₁ * B₀ + Z₁,by positivity,?_⟩
  intro T M N P R δ d J a k p D x₀ u₀ u f r bd K ck hk nk t s hs st w
  have cap := bd.caps
  have box := (r.evolution.box _ hs).mono (cap.phase _ hs)
  obtain ⟨c₀,o⟩ := cap.signed hs
  have a₁ := y₁ ck hk nk c₀ o t s st w
  have a₂ := z₁ ck hk nk box (cap.support _ hs) cap.step t s st w
  have jj := probe_mono (j a bd.threshold hs (f s)) ck.continuous hk ((t-s) • (w:Space))
  have bz := a₁.trans (add_le_add_right (mul_le_mul_of_nonneg_left jj py₁) _)
  rw [cap.net e ck hk hs t w]
  refine (abs_add_le _ _).trans ((add_le_add bz a₂).trans_eq ?_)
  unfold pass
  ring

def contribution (_r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (K : Space → ℝ) (t : ℝ) (w : Ray) (c : Profile) (b : Symbol) (s : ℝ) :=
  moment (work m q (E k p u) (B k p D u) K t w c (multiplier m b w)) s (f s) -
  moment (rayTest K t w (multiplier m b w)) s (a.net h δ s (f s))

theorem contribution_int (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (e : Smooth b) (cc : ∀ i, Continuous (c i)) (ck : ContDiff ℝ 1 K)
    (ht : t ∈ Icc 0 T) (w : Ray) :
    IntervalIntegrable (contribution r K t w c b) volume 0 t := by
  let ψ := rayTest K t w (multiplier m b w)
  have cs : ∀ i, ContDiff ℝ 1 (ψ i) := ray_smooth ck t w (normal_slot pm e w)
  have i := Retarded.along (stopped_moments r (light_family e cc ck t)) ht w
  have j := Retarded.along (stopped_moments r (light_family (c := 0) (tangential_smooth pm e)
    (fun _ => continuous_const) ck t)) ht w
  obtain ⟨g,d,cg,cd,bg⟩ := r.rates cs
  have sub : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  refine (((i.sub j).sub (cd.intervalIntegrable _ _)).sub (cg.intervalIntegrable _ _)).congr ?_
  intro s hs
  have a := sub (uIoc_subset_uIcc hs)
  simp only [contribution,(bg _ a).1,(bg _ a).2,ψ,point_balance r e cc ck t w a]

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
