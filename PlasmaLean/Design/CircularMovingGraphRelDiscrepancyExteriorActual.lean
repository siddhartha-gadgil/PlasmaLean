/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorSides
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Exterior equality across each physical sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
namespace SheetRun
variable {τ M P' D Z : ℝ} {B : ℝ → Space} {l₀ r₀ : Seed (charges e)}
    {C : ℝ} {S : ℝ} {a₀ : Space} {R' T' : ℝ} {I O : Set Space} {y₀ : Space}

variable {r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n)}
    {c₀ : Coordinates} {u : Realization τ e M P' D Z L a.p P rate B l₀ r₀}
    {E : Spacetime → Values} {m : Fin 6 → Spacetime → Space → ℝ}

variable {b : Space} {J t ξ : ℝ}


variable {n w : Space} {p₁' : Inventory x} {p₂' : Inventory y}
open scoped Classical

theorem Data.inner_sheet
    {u : Realization τ e M P' D Z L a.p P rate B (plasmaSeed x e) (plasmaSeed y e)}
    (d : Data r c₀ u (insidePlane n w) univ y₀ a₀ R' T' E m)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (align : ∀ x, c₀.axial x = -⟪n,w+x⟫)
    (stepB : ∀ t, B t = c₀.O (if t < 0 then v.F y₀ else v.G y₀))
    (length : τ ≤ 10) (s₀ : Settings s P M P' L c) (cx : p₁'.Cover M P') (cy : p₂'.Cover M P') :
    Vanishes c₀ u a₀ R' T' E m := by
  have sign (z : Space) : z ∈ insidePlane n w ↔ c₀.axial z < 0 := by
    simp [insidePlane,align]
  have matchB (z : Space) (_ : z ∈ ball a₀ R') :
      B (c₀.axial z) = c₀.O (step v H y₀ (insidePlane n w) univ z + H y₀) := by
    by_cases l : c₀.axial z < 0 <;> simp [stepB,step,sign,l]
  apply outside c₀ (T:=T') (Z:=Z) (L:=L) (M:=fun i => Function.uncurry (m i)) isOpen_ball
  intro b _ t h pt ht ph sub lo hi
  have ten := ht.le.trans d.ten
  obtain ⟨J,hJ,k⟩ := exists_between lo
  have l : h < J := by linarith
  by_cases m : c₀.axial b < 0
  · rw [abs_of_neg m] at lo hi k
    have si : ball b J ⊆ insidePlane n w := by
      intro x hx
      exact (sign x).mpr (by linarith [(abs_lt.mp (axial_bound c₀ hx)).2])
    exact d.local_patch wall matchB pt ht ph sub hJ (.inl si) (.inl (subset_univ _))
      (s₀.ref cx (ten.trans length)) (inner_start p₁' si)
      (left_quiet u s₀ cx length ten (by linarith) lo (by linarith))
  rw [abs_of_nonneg (not_lt.mp m)] at lo hi k
  have so : Disjoint (ball b J) (insidePlane n w) := by
    apply disjoint_left.mpr
    intro x hx j
    linarith [(abs_lt.mp (axial_bound c₀ hx)).1,(sign x).mp j]
  exact d.local_patch wall matchB pt ht ph sub hJ (.inr so) (.inl (subset_univ _))
    (s₀.ref cy (ten.trans length)) (middle_start p₂' so (subset_univ _))
    (right_quiet ten lo hi (u.right_plasma_to length s₀.hc s₀.hq s₀.hl cy))

theorem Data.outer_sheet
    {u : Realization τ e M P' D Z L a.p P rate B (plasmaSeed y e) (vacuumSeed (charges e))}
    (d : Data r c₀ u ∅ (insidePlane n w) y₀ a₀ R' T' E m)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (align : ∀ x, c₀.axial x = -⟪n,w+x⟫)
    (stepB : ∀ t, B t = c₀.O (if t < 0 then v.G y₀ else (H + v.correction.Y) y₀))
    (length : τ ≤ 10) (s₀ : Settings s P M P' L c) (cy : p₂'.Cover M P') :
    Vanishes c₀ u a₀ R' T' E m := by
  have sign (z : Space) : z ∈ insidePlane n w ↔ c₀.axial z < 0 := by
    simp [insidePlane,align]
  have matchB (z : Space) (_ : z ∈ ball a₀ R') :
      B (c₀.axial z) = c₀.O (step v H y₀ ∅ (insidePlane n w) z + H y₀) := by
    by_cases l : c₀.axial z < 0 <;> simp [stepB,step,sign,l,add_comm]
  apply outside c₀ (T:=T') (Z:=Z) (L:=L) (M:=fun i => Function.uncurry (m i)) isOpen_ball
  intro b _ t h pt ht ph sub lo hi
  have ten := ht.le.trans d.ten
  obtain ⟨J,hJ,k⟩ := exists_between lo
  have ne : Disjoint (ball b J) (∅ : Set Space) := disjoint_empty _
  by_cases m : c₀.axial b < 0
  · rw [abs_of_neg m] at lo hi k
    have si : ball b J ⊆ insidePlane n w := by
      intro x hx
      exact (sign x).mpr (by linarith [(abs_lt.mp (axial_bound c₀ hx)).2])
    exact d.local_patch wall matchB pt ht ph sub hJ (.inr ne) (.inl si)
      (s₀.ref cy (ten.trans length)) (middle_start p₂' ne si)
      (left_quiet u s₀ cy length ten (by linarith) lo (by linarith))
  rw [abs_of_nonneg (not_lt.mp m)] at lo hi k
  have so : Disjoint (ball b J) (insidePlane n w) := by
    apply disjoint_left.mpr
    intro x hx j
    linarith [(abs_lt.mp (axial_bound c₀ hx)).1,(sign x).mp j]
  exact d.local_patch wall matchB pt ht ph sub hJ (.inr ne) (.inr so)
    (ReferenceCell.vacuum (n:=0) (r 0)) (vacuum_start ne so)
    (right_quiet ten lo hi u.right_vacuum)

end SheetRun
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
