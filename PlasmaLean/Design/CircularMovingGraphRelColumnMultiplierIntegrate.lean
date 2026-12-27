/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnMultiplierTime

/-! # Integration on the common full-measure set of time slices -/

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
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

namespace Multiplier

open Absorption
open Change.Harmonic

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)

variable {i : Fin 6} {α η P₀ Z₀ A C : ℝ} {v ψ : ℝ → ℝ}
    {G : (ℝ × ℝ) × Space → ℝ}

variable {ε B F H₀ : ℝ} {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {J : ℝ → Y × Y → ℝ}

variable {W : ℝ → Y × Y → ℝ} {S : Set Y} {N R I D₀ : ℝ}

def av (F : ℝ → Y × Y → ℝ) (t : ℝ) := ∫ x, F t x

theorem integrate (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (test : Absorption.Test T η (2*P₀) A S W (timePart W))
    (p : 0 < η) (q : η ≤ ε) (l : ε ≤ 1) (w : Variation.Weight ε v)
    (m : Terminal T ψ) (dψ : ∀ t ∈ Icc 0 T, deriv ψ t ≤ 0)
    (n : 0 ≤ N) (b : 0 ≤ B) (o : 0 ≤ R)
    (a : JointInt T (singularPart (2*P₀+1) η v (speciesPhase r i)))
    (j : JointInt T J)
    (u : ∀ t, Integrable (Rim.missing Z₀ P₀ η v (speciesPhase r i t)) ∧
      (∫ x, Rim.missing Z₀ P₀ η v (speciesPhase r i t) x) ≤ R)
    (h : ∀ t, Integrable (ordinary (2*P₀+1) η v (speciesPhase r i) t) ∧
      (∫ x, ordinary (2*P₀+1) η v (speciesPhase r i) t x) ≤
        B * (1+log (1/ε) + Variation.A η v (speciesPhase r i t)))
    (e : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x, Pointwise r Q i α Z₀ P₀ η N H₀ v ψ W J t x) :
    total T (work r Q i α η W (timePart W)) + H₀ * total T W +
      (3/4) * (∫ t in Ioc 0 T, (-deriv ψ t) * Variation.A η v (speciesPhase r i t)) ≤
      R + T*(N*B*(1+log (1/ε))) +
      N*B*(∫ t in Ioc 0 T, ψ t * Variation.A η v (speciesPhase r i t)) +
      2*(∫ t in Ioc 0 T, ψ t * Variation.A η v (slice (Q i) t)) +
      N * total T (singularPart (2*P₀+1) η v (speciesPhase r i)) +
      (2 + 2 * |H₀|) * total T J := by
  obtain ⟨iw,if₀⟩ := work_int r test src i α
  obtain ⟨ia,iq⟩ := observed_int r i src w p q l
  unfold JointInt at iw if₀ ia iq a j
  apply time_bound (f:=av (work r Q i α η W (timePart W))) (w:=av W)
    (a:=fun t => Variation.A η v (speciesPhase r i t))
    (q:=fun t => Variation.A η v (slice (Q i) t))
    (s:=av (singularPart (2*P₀+1) η v (speciesPhase r i))) (j:=av J)
    r.pt.le m o if₀.integral_prod_left iw.integral_prod_left ia.integral_prod_left
    iq.integral_prod_left a.integral_prod_left j.integral_prod_left
  have g := log_nonneg ((one_le_div (p.trans_le q)).mpr l)
  filter_upwards [e,ae_restrict_mem measurableSet_Ioc,if₀.prod_right_ae,iw.prod_right_ae,
    ia.prod_right_ae,iq.prod_right_ae,a.prod_right_ae,j.prod_right_ae]
    with t et ht f w₀ a₀ q₀ s j₀
  exact space_bound (H:=H₀) f w₀ a₀ (u t).1 (h t).1 q₀ s j₀
    (neg_nonneg.mpr (dψ t (Ioc_subset_Icc_self ht))) (m.range t (Ioc_subset_Icc_self ht)) n b
    (show 0 ≤ 1+log (1/ε) by positivity) (u t).2 (h t).2 et

end Multiplier

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
