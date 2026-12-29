/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxMean
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxIntervals

/-! # Uniform signed currents in SI amperes across all wide enough central intervals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

namespace Aperture

open Conduction
variable {H h e a b u v t Λ δ : ℝ} {g : ℝ → ℝ}

variable {τ b₀ c ε : ℝ} {d : Device τ b₀}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ)


structure Scan (H h δ : ℝ) : Prop where
  ready : Conduction.Ready d.v d.W H Λ
  all : ∀ a b : ℝ, |a| ≤ H → |b| ≤ H → 2*h ≤ b-a →
    ∀ t ∈ Icc (0:ℝ) 10, |mean r a b t| < δ * |linkedSI d ε Λ|
  centered : ∀ u ∈ Icc h H, ∀ t ∈ Icc (0:ℝ) 10,
    |signedMean r u t| < δ * |linkedSI d ε Λ|
  balance : ∀ u ∈ Icc h H, ∀ t ∈ Icc (0:ℝ) 10, ∀ s ∈ Icc (0:ℝ) 10, t ≤ s →
    (∫ a in t..s, signedMean r u a) = displacementMean r u t - displacementMean r u s

theorem scan (he : 0 < ε) (ph : 0 < h) (pd : 0 < δ)
    (j : Conduction.Ready d.v d.W H Λ)
    (q : ∀ a b : ℝ, |a| ≤ H → |b| ≤ H →
      ∀ t ∈ Icc (0:ℝ) 10, |currentSI r (cut (sharp a b)) t| <
        (δ * perScale d ε * (2*h))*Λ) : Scan r H h δ := by
  have k (a b : ℝ) (pa : |a| ≤ H) (pb : |b| ≤ H) (l : 2*h ≤ b-a)
      (t : ℝ) (ht : t ∈ Icc (0:ℝ) 10) :
      |mean r a b t| < δ * |linkedSI d ε Λ| := by
    have w := lt_of_lt_of_le (mul_pos zero_lt_two ph) l
    rw [mean_eq r he j.1 ht,abs_div,abs_of_pos w,div_lt_iff₀ w]
    apply (q a b pa pb t ht).trans_le
    calc
      _ = δ * |linkedSI d ε Λ| * (2*h) := by rw [← perScale_eq d he j.1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left l (mul_nonneg pd.le (abs_nonneg _))
  refine ⟨j,k,?_,?_⟩
  · intro u hu t ht
    have p := ph.trans_le hu.1
    rw [← central r p j.1]
    exact k (-u) u (by simpa only [abs_neg,abs_of_pos p] using hu.2)
      (by simpa only [abs_of_pos p] using hu.2) (by linarith [hu.1]) t ht
  intro u hu t ht s hs ts
  exact band_balance r d.wall he (ready_smaller j hu.2) ht hs ts

end Aperture

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
