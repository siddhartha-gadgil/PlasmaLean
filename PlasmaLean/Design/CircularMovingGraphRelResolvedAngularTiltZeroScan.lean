/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltShiftCost

/-! # Eliminating the tail when the split includes all momenta -/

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

theorem zero_scan (r : Pulse a h m pm k p D δ R x₀ u₀ u f) (cap : Caps r C H L S)
    (la : L ≤ A) (ck : Continuous K) (hk : HasCompactSupport K) (ht : t ∈ Icc 0 T) :
    scan A f K t ≤ 0 := by
  have eq (s) (hs : s ∈ Icc 0 T) (v : Space) : probe A (f s) K v = 0 := by
    rw [probe_eq ck hk]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (cap.support s hs),
      ae_restrict_mem (MeasurableSet.univ.prod (slots_meas A).compl)] with z h hz
    simp [h (fun g => hz.2 ⟨mem_univ _,closedBall_subset_closedBall la g⟩)]
  have a (w : Ray) : (∫ s in (0:ℝ)..t, probe A (f s) K ((t-s) • (w:Space))) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact eq s (Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hs)) _
  unfold scan
  simp only [a,integral_zero,le_refl]

theorem budget_at_cap (cap : Caps r C H L S) (la : L ≤ A) :
    ∃ J, Budget r C H A A S J := by
  obtain ⟨J,j⟩ := (isCompact_Icc (a:=0) (b:=T)).exists_bound_of_continuousOn
    (size_cont k p u H).continuousOn
  have off (s) (hs : s ∈ Icc 0 T) : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 A → f s z = 0 :=
    (cap.support _ hs).mono fun _ h l => h fun x => l (closedBall_subset_closedBall la x)
  refine ⟨J,⟨cap.time,cap.radius.trans la,cap.phase,cap.gain,off,cap.step,cap.winding⟩,
    cap.radius.trans la,?_,fun s hs => (le_abs_self _).trans (j s hs)⟩
  rw [← r.initial]
  exact off 0 ⟨le_rfl,p⟩


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
