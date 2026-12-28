/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailTangent

/-! # Integrating positive high momentum errors in either order -/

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

namespace Tail

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    (r : Pulse a h m pm k p D δ R x₀ u₀ u f)


variable {A t : ℝ} {K : Space → ℝ} {F : Ray → ℝ → ℝ}

def pass (A : ℝ) (f : ℝ → Total) (K : Space → ℝ) (t : ℝ) (w : Ray) (s : ℝ) :=
  probe A (f s) K ((t-s) • (w:Space))

include r in
theorem pass_cont (ck : Continuous K) (hk : HasCompactSupport K) (A t : ℝ) :
    ContinuousOn (Function.uncurry (pass A f K t)) (univ ×ˢ Icc 0 T) := by
  have m : ContinuousOn (fun z : Ray × ℝ => f z.2) (univ ×ˢ Icc 0 T) :=
    (r.evolution.equation.cont.comp continuous_snd).continuousOn
  have c : Continuous (fun z : Ray × ℝ => (t-z.2) • (z.1:Space)) := by fun_prop
  exact (probe_cont ck hk A).comp_continuousOn (m.prodMk c.continuousOn)

theorem scan_nonneg (A : ℝ) (f : ℝ → Total) (K : Space → ℝ) (pt : 0 ≤ t) :
    0 ≤ scan A f K t :=
  integral_nonneg fun _ => intervalIntegral.integral_nonneg pt fun _ _ => probe_nonneg ..

theorem radial_int (ct : ContinuousOn (Function.uncurry F) (univ ×ˢ Icc 0 T))
    (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s => ∫ w, F w s ∂sphereLaw) volume 0 t := by
  have i : Integrable (Function.uncurry F) (sphereLaw.prod (volume.restrict (Icc 0 t))) := by
    have a := Measure.prod_restrict (μ := sphereLaw) (ν := volume) univ (Icc 0 t)
    rw [Measure.restrict_univ] at a
    rw [a]
    exact (ct.mono (prod_mono Subset.rfl (Icc_subset_Icc_right ht.2))).integrableOn_compact
      (isCompact_univ.prod isCompact_Icc)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr i.integral_prod_right

theorem split_time {F H J : ℝ → ℝ} {N : ℝ} (pt : 0 ≤ t)
    (i : IntervalIntegrable H volume 0 t)
    (j : IntervalIntegrable J volume 0 t)
    (h : ∀ s ∈ Icc 0 t, |F s| ≤ H s + N * J s) :
    |∫ s in (0:ℝ)..t, F s| ≤
      (∫ s in (0:ℝ)..t, H s) + N * (∫ s in (0:ℝ)..t, J s) := by
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add i (j.const_mul _),
    ← Real.norm_eq_abs,intervalIntegral.integral_of_le pt,intervalIntegral.integral_of_le pt]
  refine norm_integral_le_of_norm_le (i.add (j.const_mul N)).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact (Real.norm_eq_abs _).trans_le (h s (Ioc_subset_Icc_self hs))

end Tail
end Retarded

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
