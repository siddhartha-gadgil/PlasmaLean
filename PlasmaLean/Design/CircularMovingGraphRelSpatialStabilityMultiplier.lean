/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPreassigned
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityTilt

/-! # Charge-neutral spatial multipliers and nonvanishing in the core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


variable {w w' : Total} {u₀ : MaxwellGroup.State} {β : Space → ℝ}

/-- A bounded multiplier of all the populations, depending only
on the position, preserves exact neutrality at every spatial fibre
where the original neutrality holds. -/
theorem multiplier (m : Measurable β) (d : ∀ x, |β x - 1| ≤ δ)
    (z : ∀ᵐ x, Species.density (charges e) w x = 0) :
    ∃ w' : Total, Neutral (charges e) δ w w' ∧ ∀ᵐ u ∂ν, w' u = β u.1 * w u := by
  have bound (x) : ‖β x‖ ≤ 1+δ := by
    rw [Real.norm_eq_abs]
    linarith only [(abs_le.mp (d x)).1,(abs_le.mp (d x)).2,abs_le.mpr
      (show -(1+δ) ≤ β x ∧ β x ≤ 1+δ by constructor <;>
        linarith only [(abs_le.mp (d x)).1,(abs_le.mp (d x)).2])]
  have i : Integrable (fun u => β u.1*w u) ν := (L1.integrable_coeFn w).bdd_mul
    (m.comp measurable_fst).aestronglyMeasurable (c:=1+δ) (ae_of_all _ fun u => bound _)
  let w' := i.toL1 _
  have j : ⇑w' =ᵐ[ν] fun u => β u.1*w u := i.coeFn_toL1
  refine ⟨w',⟨?_,?_⟩,j⟩
  · filter_upwards [j] with u a
    refine ⟨?_,fun k => absurd (mem_univ u.1) k⟩
    rw [a,← sub_one_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (d _) (abs_nonneg _)
  filter_upwards [z,Measure.ae_ae_of_ae_prod j] with x hx h
  unfold Species.density at hx ⊢
  calc
    _ = ∫ y, β x * (w (x,y) * charges e y.1) ∂Species.μ := by
      apply integral_congr_ae
      filter_upwards [h] with y hy
      rw [hy,mul_assoc]
    _ = 0 := by rw [integral_const_mul,hx,mul_zero]

/-- Every point in the nominal core up to a null set has a nonzero
launch. This follows directly from the unit electron count. -/
theorem active_fibres (init : Initialized v H x y e 1 M P₀ R Λ w u₀) :
    ∀ᵐ z, z ∈ scaledInner v Λ → ¬ (∀ᵐ y ∂Species.μ, w (z,y) = 0) := by
  filter_upwards [Measure.ae_ae_of_ae_prod init.2.1] with z h hz m
  have l : (inventory x).cell 0 = 0 := by
    rw [Column.Inventory.initial _ e (by norm_num)]
    apply Lp.ext
    refine EventuallyEq.trans (seedCell_ae _) (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 1 Species.μ).symm)
    filter_upwards [h,m] with y hy j
    exact (hy.1 hz).symm.trans j
  have p : (0:ℝ) ∈ Icc 0 10 := by norm_num
  have a := Measurements.electron (z:=x) (u:=(inventory x).cell 0) ((inventory x).test p) p
  have k : rawCount (0:Cell) 2 = 0 :=
    integral_eq_zero_of_ae (species_ae (Lp.coeFn_zero ℝ 1 Species.μ) _)
  exact zero_ne_one ((k.symm.trans (l ▸ a)))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
