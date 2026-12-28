/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFrameLimit

/-! # Local frame estimates for the sampled trajectories -/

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

open Discrepancy
variable {τ β : ℝ} {Y : Fin 6 → Spacetime → Space → ℝ}
    {V : Spacetime → Frame} {Z : Spacetime → ℝ} {x : Space}
variable {T₀ : ℕ → ℝ} {f₀ : ℕ → ℝ → Total} {g₀ : Fin 6 → Spacetime → Space → ℝ}
    {b₀ : ℕ → Space} {z₀ ι : ℕ → ℕ} {G₀ : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {σ : Sensors} {P : Parameters}

def observedError (L : ℝ) (D H : Flight.Field) (x : Space) (V : Spacetime → Frame)
    (P Y : Fin 6 → Spacetime → Space → ℝ) (z : Spacetime) :=
  fieldError D H x V z + phaseGap L P Y z

theorem FrameLimit.observe (j : FrameLimit τ A β V Y) (a : Sample T₀ f₀ S L C b₀ σ P G₀ z₀ g₀)
    (al : A ≤ L) {n : ℕ} (time : τ ≤ T₀ (z₀ n)) (D H : Flight.Field) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 τ), ∀ᵐ x : Space, x ∈ ball (0:Space) (2*τ+5) →
      let z := WithLp.toLp 2 (s,x)
      let y := b₀ (z₀ n)
      Snapshot D H s (f₀ (z₀ n) s) (x+y) A β (V z)
        |observedError L D H y V (approximate T₀ G₀ b₀ z₀ n) Y z| := by
  let y := b₀ (z₀ n)
  have m := (measurePreserving_add_right (volume : Measure Space) y).quasiMeasurePreserving
  filter_upwards [approximate_slot a time,screen_ae j.electric,screen_ae j.support,
    screen_ae j.rep,ae_restrict_mem measurableSet_Ioc] with s hs e v b h
  have t : s ∈ Icc 0 (T₀ (z₀ n)) := ⟨h.1.le,h.2.trans time⟩
  filter_upwards [hs,e,v,b,m.ae (L1.integrable_coeFn (f₀ (z₀ n) s)).prod_right_ae,
    m.ae (Measure.ae_ae_of_ae_prod (a.cap _ s t))] with x hx m₁ m₂ m₃ i j p
  let z := WithLp.toLp 2 (s,x)
  have o := m₂ p
  have q : ∀ᵐ u ∂Species.μ, u.2 ∉ closedBall 0 L → (V z).2.2 u = 0 :=
    o.mono fun _ l g => l (fun k => g (closedBall_subset_closedBall al k))
  have k := phase_identify (z:=z) (P:=approximate T₀ G₀ b₀ z₀ n)
    (f:=fun u => f₀ (z₀ n) s (x+y,u)) i j q hx (m₃ p)
  have d : 0 ≤ phaseGap L (approximate T₀ G₀ b₀ z₀ n) Y z :=
    k ▸ integral_nonneg (fun _ => abs_nonneg _)
  have b' (X : Flight.Field) (u : Space) :
      ‖X.val s (x+y)-u‖ = ‖X.val z.fst (y+z.snd)-u‖ := by rw [add_comm x]; rfl
  refine ⟨m₁ p,o,?_,?_,?_⟩
  · refine le_trans ?_ (le_abs_self _)
    exact (b' _ _).trans_le ((le_add_of_nonneg_right (norm_nonneg _)).trans
      (le_add_of_nonneg_right d))
  · refine le_trans ?_ (le_abs_self _)
    exact (b' _ _).trans_le ((le_add_of_nonneg_left (norm_nonneg _)).trans
      (le_add_of_nonneg_right d))
  exact k.trans_le ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
    (le_abs_self _))

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
