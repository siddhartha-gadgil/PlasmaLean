/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltShiftCost

/-! # Separate the shifted impulse from the original light-cone moment -/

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

theorem impulse_eq (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (e : Smooth b) (cc : ∀ i, Continuous (c i)) (s : Regular g) (ck : ContDiff ℝ 1 K)
    (ht : t ∈ Icc 0 T) :
    (∫ y in (0:ℝ)..t, ∫ w : Ray, moment (light K t w c b) y (f y) ∂sphereLaw) =
      bill K f t b c (fun w => rayTest K t w (flux m g 0 w)) - impulse m g K f t 0 := by
  have i := stopped_moments r (light_family e cc ck t)
  have j := stopped_moments r (flux_family pm s ck.continuous t 0)
  rw [(interchange i ht).2,eq_sub_iff_add_eq,impulse,sub_zero,← integral_add
    (interchange i ht).1 (interchange j ht).1]
  unfold bill
  apply integral_congr_ae
  filter_upwards with w
  exact (intervalIntegral.integral_add (along i ht w) (along j ht w)).symm


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
