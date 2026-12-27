/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnDeviationRegion

/-! # Lower semicontinuity from actual column histories -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff

open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction
open Mild.Pulse (Sample Weight Test)
open Pulse.Transport
open Average (Spacetime)

variable {S C L A b : ℝ} {τ : ℕ → ℝ} {z : ℕ → ℕ}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}

variable {s : Sensors} {P : Parameters} {ι : ℕ → ℕ} {f : ℕ → ℝ → Total}
    {U : ℝ → Cell} {ψ : ℝ × Space → ℝ}

theorem deviation (w : Sample τ f S L C (fun _ => 0) s P F z g)
    (ha : A ∈ Ioo 0 S) (mon : StrictMono ι) (cu : Continuous U)
    (c : Continuous ψ) (nn : ∀ x, 0 ≤ ψ x)
    (off : ∀ t x, x ∉ ball (0:Space) b → ψ (t,x) = 0) :
    Integrable (fun x => ‖cellsOf L g (WithLp.toLp 2 x) - U x.1‖ * ψ x) (strip A) ∧
    ∀ {M : ℕ → ℝ} {W : ℝ}, Tendsto M atTop (𝓝 W) →
      (∀ᶠ n in atTop, (∫ t in (0:ℝ)..A, ∫ x,
        ‖atPoint (f (z (ι n)) t) x - U t‖ * ψ (t,x)) ≤ M n) →
      (∫ x, ‖cellsOf L g (WithLp.toLp 2 x) - U x.1‖ * ψ x ∂strip A) ≤ W := by
  let j := fun x : ℝ × Space => ‖cellsOf L g (WithLp.toLp 2 x) - U x.1‖ * ψ x
  let D : Set (ℝ × Space) := Prod.snd ⁻¹' ball (0:Space) b
  have me : MeasurableSet D := measurable_snd measurableSet_ball
  have id : D.indicator j = j := by
    funext x
    by_cases k : x ∈ D
    · exact indicator_of_mem k _
    rw [indicator_of_notMem k]
    simp [j,off x.1 x.2 k]
  have r := tube_region w ha.2 b
  have i : Integrable j (tube A b) := tube_cost r.limit r.states.2 cu c
  rw [tube_restrict] at i
  constructor
  · change Integrable j (strip A)
    rw [← id]
    exact (integrable_indicator_iff me).mpr i
  intro M W lim bd
  change (∫ x, j x ∂strip A) ≤ W
  rw [← show (∫ x, j x ∂tube A b) = ∫ x, j x ∂strip A by
    rw [tube_restrict,← integral_indicator me,id] ]
  apply tube_lower r mon cu c nn lim
  obtain ⟨a,lt,gt⟩ := exists_between ha.2
  filter_upwards [bd,(w.mono.comp mon).tendsto_atTop.eventually (w.reach a gt)] with n hn ht
  apply le_trans _ hn
  apply le_of_eq
  rw [intervalIntegral.integral_of_le ha.1.le,tube,integral_prod _
    (tube_cost (r.seq (ι n)) (r.states.1 _) cu c)]
  apply integral_congr_ae
  filter_upwards [slices w ha.2 0 b] with t e
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ball (0:Space) b)
    (f:=fun x => ‖atPoint (f (z (ι n)) t) x - U t‖ * ψ (t,x))
    (fun x hx => by rw [off t x hx,mul_zero])]
  apply integral_congr_ae
  filter_upwards [e.2 (ι n) (lt.trans_le ht)] with x hx
  simpa only [add_zero] using congrArg (fun u => ‖u-U t‖ * ψ (t,x)) hx

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
