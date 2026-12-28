/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakRead

/-! # Local strong limits meet the exact translated path criterion -/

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

def Cluster (D H : ℕ → Flight.Field) (f : ℕ → ℝ → Total) (b : ℕ → Space)
    (τ A β : ℝ) :=
  ∃ V : Atlas, Integrable V ∧ ∀ d₀ > 0, ∃ᶠ n in atTop, ∃ Z,
    Fits (D n) (H n) (f n) (b n) A β τ V Z ∧ (∫ z, Z z) ≤ d₀

theorem FrameLimit.cluster (j : FrameLimit τ A β V Y)
    (a : Sample T₀ f₀ S L C b₀ σ P G₀ z₀ g₀)
    (al : A ≤ L) (time : τ < S) (mono : StrictMono ι)
    (D H : ℕ → Flight.Field)
    (field : Tendsto (fun n =>
      ∫ z, fieldError (D (z₀ (ι n))) (H (z₀ (ι n))) (b₀ (z₀ (ι n))) V z ∂region₀ τ)
        atTop (𝓝 0))
    (phase : ∀ i, Flat.Bulk τ L (canvas τ)
      (fun n z => aligned T₀ G₀ b₀ z₀ i (ι n) z.1 z.2 - Y i z.1 z.2)) :
    Cluster D H f₀ b₀ τ A β := by
  let B n := approximate T₀ G₀ b₀ z₀ (ι n)
  let seq := z₀ ∘ ι
  let E (n : ℕ) := observedError L (D (seq n)) (H (seq n)) (b₀ (seq n)) V (B n) Y
  obtain ⟨i,lim⟩ := phase_sum (P₀:=B) phase
  have g n := j.field_int (D (seq n)) (H (seq n)) (b₀ (seq n))
  have k : Tendsto (fun n => ∫ z, |E n z| ∂region₀ τ) atTop (𝓝 0) := by
    have t := field.add lim
    rw [add_zero] at t
    refine t.congr (fun n => ?_)
    erw [← integral_add (g n) (i n)]
    apply integral_congr_ae
    filter_upwards with z
    exact (abs_of_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _))))).symm
  obtain ⟨W,int,m,eq⟩ := build_profile j.int
  have l : Tendsto seq atTop atTop := a.mono.tendsto_atTop.comp mono.tendsto_atTop
  refine ⟨W,int,?_⟩
  intro d₀ pd
  apply l.frequently
  apply Eventually.frequently
  filter_upwards [l.eventually (a.reach τ time),k.eventually (gt_mem_nhds pd)] with n h p
  obtain ⟨Z,int',m',pos,c,eq'⟩ := build_error (Z:=E n) ((g n).add (i n))
  refine ⟨Z,⟨int,m,int',m',pos,?_⟩,c.trans_le (le_of_lt p)⟩
  filter_upwards [eq,eq',j.observe a al (n:=ι n) h (D (seq n)) (H (seq n))] with s e v y
  filter_upwards [e,v,y] with x b₁ b₂ b₃ p
  rw [b₁ p,b₂ p]
  exact b₃ p

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
