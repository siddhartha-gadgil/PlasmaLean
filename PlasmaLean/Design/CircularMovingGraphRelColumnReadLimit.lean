/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnReading

/-! # Convergence of the physical streaming term on shorter cylinders -/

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
    {f : ℕ → ℝ → Total} {s : Sensors} {P : Parameters}
    {D H : ℕ → Field} {X Y : ℝ × Space → Space} {ι : ℕ → ℕ}
    {m q : Fin 6 → ℝ} {φ : Weight}

theorem read_point {v : ℕ → Cell} {u : Cell} (h : CellLimit P s L v u)
    {U : ℕ → Values} {V : Values} (a : Tendsto U atTop (𝓝 V))
    (i : StrictMono ι) {ψ : Pulse.Transport.Probe} {M : ℝ}
    (d : LinearGrowth ψ M) (x : Space) :
    Tendsto (fun n => integralTest (ψ x (U n)) (v (ι n))) atTop
      (𝓝 (integralTest (ψ x V) u)) := by
  apply tendsto_of_sub_tendsto_zero _ ((h.whole (d.slot x V)).comp i.tendsto_atTop)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have l := (tendsto_iff_norm_sub_tendsto_zero.mp a).const_mul (Pulse.Transport.capacity s L M)
  rw [mul_zero] at l
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => d.stable (h.seq (ι n)) x (U n) V) l

def observation (D H : ℕ → Field) (n : ℕ) (x : ℝ × Space) :=
  ((D n).val x.1 x.2,(H n).val x.1 x.2)

variable (w : Sample τ f S L C (fun _ => 0) s P F z g)
    (ha : A < S) (pm : ∀ i, 0 < m i) (d : ∀ i, ContDiff ℝ 1 (φ i)) (j : Test φ)
    (i : StrictMono ι) (a : ∀ᵐ x ∂tube A b,
      Tendsto (fun n => observation D H (z (ι n)) x) atTop (𝓝 (X x,Y x)))

def successive (m q : Fin 6 → ℝ) (φ : Weight) (τ : ℕ → ℝ) (L : ℝ)
    (F : Fin 6 → ℕ → Spacetime → Space → ℝ) (z : ℕ → ℕ) (D H : ℕ → Field) (n : ℕ) :=
  reading m q φ (Function.uncurry (D (z n)).val) (Function.uncurry (H (z n)).val)
    (slicesAt τ L F z n)

def Controlled (D H : ℕ → Field) (A b : ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Ioc (0:ℝ) A ×ˢ ball (0:Space) b,
    ‖observation D H n x‖ ≤ B

include w ha pm d j i a

theorem read_limit (q : Fin 6 → ℝ) (h : Controlled D H A b) :
    Integrable (reading m q φ X Y (density L g)) (tube A b) ∧
    (∀ᶠ n in atTop, Integrable (successive m q φ τ L F z D H (ι n)) (tube A b)) ∧
    Tendsto (fun n => ∫ x, successive m q φ τ L F z D H (ι n) x ∂tube A b) atTop
      (𝓝 (∫ x, reading m q φ X Y (density L g) x ∂tube A b)) := by
  obtain ⟨M,c⟩ := streaming_growth pm q d j.supp
  obtain ⟨B,u⟩ := h
  let R := Pulse.Transport.capacity s L M * (1+B)
  have t := tube_region w ha b
  have meas (n) : AEStronglyMeasurable (successive m q φ τ L F z D H (ι n)) (tube A b) :=
    reading_meas w ha pm q d j _ _ _ _

  have e : ∀ᵐ x ∂tube A b, x ∈ Ioc (0:ℝ) A ×ˢ ball (0:Space) b := by
    rw [tube,Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_ball)
  have seq := (w.mono.comp i).tendsto_atTop.eventually u
  have bound : ∀ᶠ n in atTop, ∀ᵐ x ∂tube A b, ‖successive m q φ τ L F z D H (ι n) x‖ ≤ R := by
    filter_upwards [seq] with n y
    filter_upwards [t.states.1 (ι n),e] with x hx h
    refine ((c x.1).bound hx x.2 _).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right ?_ _) (Pulse.Transport.capacity_nonneg _ _ (c x.1).nonneg))
    rw [values_norm]
    exact y x h
  have l : ∀ᵐ x ∂tube A b, Tendsto (fun n => successive m q φ τ L F z D H (ι n) x)
      atTop (𝓝 (reading m q φ X Y (density L g) x)) := by
    filter_upwards [t.cells,a] with x hx lx
    exact read_point hx ((values_cont.tendsto _).comp lx) i (c x.1) x.2
  refine ⟨Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop meas l) R ?_,
    bound.mono fun n j => Integrable.of_bound (meas n) R j,
    tendsto_integral_filter_of_dominated_convergence (fun _ => R) (.of_forall meas) bound
      (integrable_const _) l⟩
  filter_upwards [t.states.2,a,e] with x hx lx h
  refine ((c x.1).bound hx x.2 _).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right ?_ _) (Pulse.Transport.capacity_nonneg _ _ (c x.1).nonneg))
  rw [values_norm]
  exact le_of_tendsto lx.norm (seq.mono fun _ y => y x h)

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
