/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildCapped

/-! # Separate fuel bounds for the original kinetic equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

variable (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
  {T : ℝ} (p : 0 ≤ T) (D : Field)

/-- On the selected species the local gain cannot raise their common
ceiling. This allows the product ceiling to grow while fuel stays bounded. -/
def Consumes (S : Set (Fin 6)) (C T ρ M N : ℝ) (F : ℝ → Total → Total) :=
  ∀ t ∈ Icc 0 T, ∀ x, Box (M+t*N) x → Capped S C x → Capped S (ρ*C) (F t x)

variable {m q pm k p D}
  {ρ M N C : ℝ} {S : Set (Fin 6)} {F : ℝ → Total → Total} {K : ℝ≥0}
  {f : ℝ → Total} {x₀ : Total} {u : History T} {u₀ : MaxwellGroup.State}

theorem fuel_extended (e : Solves (flights m q pm k p D 1 u) ρ (extendGain p M N F) x₀ T f)
    (i : Box M x₀)
    (b : Safe F K T ρ M N) (w : Consumes S C T ρ M N F)
    (c : 0 ≤ C) (a : Capped S C x₀) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Capped S C (f t) := by
  have g := streams m q pm k p D 1 ENNReal.one_ne_top u
  have G := b.extend p
  have H := G.clipOnly S C
  obtain ⟨v,r⟩ := solve H g p ρ x₀
  have l (s : ℝ) (hs : s ∈ Icc 0 T) : Box (M+s*N) (v s) :=
    r.box g (preserves_box m q pm k p D 1 u) H i
      (fun _ hj => b.bounded p hj _) hs
  have z (s : ℝ) (hs : s ∈ Icc 0 T) :
      Capped S (ρ*C) (extendGain p M N F s (clipOnly S C (v s))) := by
    have y := (l s hs).clipOnly S C
    rw [extend_eq p hs,y.fix]
    exact w s hs _ y (clipOnly_cap S c _)
  have y := r.capped H b.loss c a z
  have j : Solves (flights m q pm k p D 1 u) ρ (extendGain p M N F) x₀ T v := by
    refine ⟨r.cont,?_⟩
    intro s hs
    rw [r.equation s hs]
    congr 1
    apply intervalIntegral.integral_congr
    intro j hj
    dsimp only
    rw [(y j (uIcc_subset_Icc ⟨le_rfl,p⟩ hs hj)).fix]
  rw [e.unique G g j ht]
  exact y t ht

theorem Evolution.fuel (e : Evolution m q pm k p D ρ M N F x₀ u₀ u f)
    (b : Safe F K T ρ M N) (w : Consumes S C T ρ M N F)
    (c : 0 ≤ C) (a : Capped S C x₀) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Capped S C (f t) := by
  have g := streams m q pm k p D 1 ENNReal.one_ne_top u
  have i := e.box 0 ⟨le_rfl,p⟩
  rw [e.equation.initial g p,zero_mul,add_zero] at i
  exact fuel_extended (m:=m) (q:=q) (pm:=pm) (k:=k) (p:=p) (D:=D) (u:=u)
    e.extended i b w c a t ht

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
