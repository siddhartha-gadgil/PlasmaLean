/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnCombineTest

/-! # Combining the six species estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species
open Absorption

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {rate : Fin 6 → ℝ}

def SourceEstimate (Q : Fin 6 → ℝ × ℝ → Space → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    ∀ η ε : ℝ, 0 < η → η ≤ ε → ε ≤ 1 → ∀ v : Fin 6 → ℝ → ℝ,
      (∀ i, Variation.Weight ε (v i)) →
      Variation.total η v (fun i => slice (Q i) t) ≤ K*(1+Variation.variation r η v t)

def UniformBound (rate : Fin 6 → ℝ) (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ v : Fin 6 → ℝ → ℝ,
    (∀ i, Accept (rate i) ε (v i)) → ∃ δ > (0:ℝ), ∀ η ∈ Ioc 0 (min ε δ),
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), Variation.variation r η v t ≤ B*(1+log (1/ε))

/-- Combining slots only needs an a.e. bound for their source integrals.
Nonnegative source contributions allow upper comparison without a separate source representative. -/
theorem uniform_variation (s : ∀ i, SlotEstimate r Q i (rate i)) (q : SourceEstimate r Q) :
    ∃ B : ℝ, 0 ≤ B ∧ UniformBound r rate B := by
  obtain ⟨K,k,u⟩ := q
  unfold SlotEstimate at s
  choose c C pc pC b using s
  let c₀ := Finset.univ.inf' Finset.univ_nonempty c
  have pc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun i _ => pc i
  have lo (i) : c₀ ≤ c i := Finset.inf'_le _ (Finset.mem_univ i)
  have m : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => pC i
  let J := (∑ i, C i)*(1+K)
  have pJ : 0 ≤ J := by unfold J; positivity
  have pt := r.pt
  refine ⟨exp (J*T)*((∑ i, C i)*(1+K*T)),by positivity,fun ε pe le v av =>
    ⟨min (ε^2/2) (c₀*ε),by positivity,fun η h => ?_⟩⟩
  have p := h.1
  obtain ⟨e,d₀⟩ := le_min_iff.mp h.2
  obtain ⟨small,cut⟩ := le_min_iff.mp d₀
  have w : ∀ i, Variation.Weight ε (v i) := fun i => (av i).kind
  let F := fun i t => Variation.A η (v i) (speciesPhase r i t)
  let G := fun i t => Variation.A η (v i) (slice (Q i) t)
  have hi : ∀ i, IntegrableOn (F i) (Ioc 0 T) :=
    fun i => Variation.A_time (species_meas r i) (ae_of_all _ (Variation.species_slot r i))
      (w i) p e le
  have n : ∀ i t, 0 ≤ F i t + G i t := fun i _ =>
    add_nonneg (Variation.A_nonneg (w i) p _) (Variation.A_nonneg (w i) p _)
  have j : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ i, F i t + G i t ≤
      Variation.variation r η v t + K*(1+Variation.variation r η v t) := by
    filter_upwards [u] with t ht
    intro i
    exact add_le_add (Variation.component w p (fun l => speciesPhase r l t) i)
      ((Variation.component w p _ i).trans (ht η ε p e le v w))
  have t₀ := assemble_slots (G:=G) pt k
    (show 1 ≤ 1+log (1/ε) by linarith [log_nonneg ((one_le_div pe).mpr le)])
    hi (V:=Variation.variation r η v) (fun _ => rfl) n j C pC
    (fun i => b i η ε p e le small (cut.trans (mul_le_mul_of_nonneg_right (lo i) pe.le))
      (v i) (av i))
  rw [mul_assoc (exp (J*T))]
  exact t₀.ae_le pt pJ (Variation.variation_time r w p e le)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Multiplier
