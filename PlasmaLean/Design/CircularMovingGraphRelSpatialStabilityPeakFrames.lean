/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakCanvas

/-! # Reading each translated phase sample on an interior prefix -/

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

def phaseGap (L : ℝ) (P Y : Fin 6 → Spacetime → Space → ℝ) (z : Spacetime) :=
  ∑ i, ∫ p in closedBall (0:Space) L, |P i z p - Y i z p|

theorem phase_identify {f : Species.Momentum → ℝ} {u : Cell}
    {P : Fin 6 → Spacetime → Space → ℝ} {z : Spacetime}
    (i : Integrable f Species.μ)
    (h : ∀ᵐ p ∂Species.μ, p.2 ∉ closedBall 0 L → f p = 0)
    (g : ∀ᵐ p ∂Species.μ, p.2 ∉ closedBall 0 L → u p = 0)
    (a : ∀ j, ∀ᵐ p : Space, P j z p = f (j,p))
    (b : ∀ j, ∀ᵐ p : Space, Y j z p = u (j,p)) :
    (∫ p, |f p-u p| ∂Species.μ) = phaseGap L P Y z := by
  have t : Integrable (fun p => |f p-u p|) Species.μ := (i.sub (L1.integrable_coeFn u)).abs
  rw [integral_prod _ t,integral_count,phaseGap]
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards [a j,b j,species_ae h j,species_ae g j] with p h₁ h₂ a₁ a₂
  by_cases hp : p ∈ closedBall (0:Space) L
  · rw [indicator_of_mem hp,h₁,h₂]
  rw [indicator_of_notMem hp,a₁ hp,a₂ hp,sub_zero,abs_zero]

def approximate (T₀ : ℕ → ℝ) (G₀ : Fin 6 → ℕ → Spacetime → Space → ℝ)
    (b₀ : ℕ → Space) (z₀ : ℕ → ℕ) (n : ℕ) (i : Fin 6) :=
  aligned T₀ G₀ b₀ z₀ i n

theorem approximate_slot (a : Sample T₀ f₀ S L C b₀ σ P G₀ z₀ g₀) {n : ℕ}
    (time : τ ≤ T₀ (z₀ n)) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 τ), ∀ᵐ x : Space, ∀ i, ∀ᵐ p,
      approximate T₀ G₀ b₀ z₀ n i (WithLp.toLp 2 (t,x)) p =
        f₀ (z₀ n) t (x+b₀ (z₀ n),i,p) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have h := ae_all_iff.mpr (fun i => a.represents i (z₀ n))
  have sub : Ioo 0 τ ⊆ Ioc 0 (T₀ (z₀ n)) := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right time)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset sub h] with t ht hs
  have st : t ∈ Ioo 0 (T₀ (z₀ n)) := ⟨ht.1,ht.2.trans_le time⟩
  filter_upwards [(measurePreserving_add_right volume (b₀ (z₀ n))).quasiMeasurePreserving.ae
    (ae_all_iff.mpr hs)] with x hx i
  rw [approximate,aligned_eq (x:=WithLp.toLp 2 (t,x)) st i]
  have e : Pulse.move (b₀ (z₀ n)) (WithLp.toLp 2 (t,x)) =
      WithLp.toLp 2 (t,x+b₀ (z₀ n)) := by
    rw [Pulse.move,Pulse.offset,← WithLp.toLp_add]
    simp
  simp only [Rel.Kernel.Local.Reaction.centered,e]
  exact hx i

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
