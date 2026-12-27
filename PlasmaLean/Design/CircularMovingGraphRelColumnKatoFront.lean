/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnKatoReference
public import PlasmaLean.Design.CircularMovingGraphRelColumnFront

/-! # Fixed-width convex tests for the planar comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
open Fields MeasureTheory Set Filter Topology Metric Real Planar
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Flight Flight.Species

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    (r : Realization T e M P D Z L d par angle H l r₀)
    {Q : Fin 6 → ℝ × ℝ → Space → ℝ} {α a b R : ℝ}
    {φ : ℝ × ℝ → ℝ} {ρ : Space → ℝ} {W : ℝ × Space → ℝ}

def field (i : Fin 6) (y : Front.Phase) :=
  (speciesFlow r i y.1.1 (y.1.2,y.2)).2

def discrepancy (i : Fin 6) (a b R : ℝ) (W : ℝ × Space → ℝ) (y : Front.Phase) :=
  phi R (averaged r i a b y.1.1 (y.1.2,y.2) - W (y.1.1,y.2))

theorem lhs_eq (i : Fin 6) (a b R : ℝ) (p : ContDiff ℝ 1 φ) (c : ContDiff ℝ 1 ρ)
    (W : ℝ × Space → ℝ) (t : ℝ) (x : Y) :
    lhs R (tensor φ ρ) (reference W) (averaged r i a b) (speciesFlow r i) t x =
      Front.integrand i (field r i) (discrepancy r i a b R W) φ ρ ((t,x.1),x.2) := by
  unfold lhs acting
  rw [tensor_action p c]
  rfl

theorem rhs_eq (Q : Fin 6 → ℝ × ℝ → Space → ℝ) (i : Fin 6) (α a b R : ℝ)
    (w : ContDiff ℝ 1 W) (t : ℝ) (x : Y) :
    rhs R (tensor φ ρ) (reference W) (source r Q i a b) (fun y => softRate α b y.2)
        (speciesFlow r i) (error r i α a b) t x =
      φ (t,x.1) * ρ x.2 *
        (|source r Q i a b t x - fderiv ℝ W (t,x.2) (1,field r i ((t,x.1),x.2))| +
          R * ∑ j, (error r i α a b t j x)^2 / softRate α b x.2) := by
  unfold rhs cost
  rw [sub_sub,reference_action w]
  rfl

/-- Fixed-width comparison for the actual planar trajectory and an arbitrary
C¹ radial reference, with the terminal term discarded by its sign. -/
theorem front (src : SourceRep T L d par (linePhase r.b r.g) Q)
    (i : Fin 6) (law : ∀ s, 0 < s → angle i s = α/s^3) (pα : 0 ≤ α)
    (pa : 0 < a) (pb : 0 < b) (p : 0 < R)
    (w : ContDiff ℝ 1 W) (s : ∀ t x y, ‖x‖ = ‖y‖ → W (t,x) = W (t,y))
    {U V : ℝ} (cp : ContDiff ℝ 1 φ) (sg : ∀ x, 0 ≤ φ x)
    (off : ∀ t z, U < |z| → φ (t,z) = 0)
    (c : ContDiff ℝ 1 ρ) (m : ∀ y, 0 ≤ ρ y)
    (v : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y)
    (lo : ∀ y, ‖y‖ < 2*b → ρ y = 0) (hi : ∀ y, V < ‖y‖ → ρ y = 0) :
    Comparison T R (tensor φ ρ) (reference W) (averaged r i a b) (source r Q i a b)
      (fun x => softRate α b x.2) (speciesFlow r i) (error r i α a b)
      (averagedStart l r₀ Z i a b) := by
  obtain ⟨_,k,l⟩ := probe_tensor (T:=T) cp sg off c m v lo hi
  exact comparison r src i law pα pa pb p k l (reference_one w) (fun t _ => s t)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change.Kato
