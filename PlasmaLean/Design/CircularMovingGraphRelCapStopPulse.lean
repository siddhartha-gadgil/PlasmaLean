/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapStopBase

/-! # Stopping smoothed pulses on a common field history -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


variable {q m : Fin 6 → ℝ} {S T ρ M N P R δ : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

theorem Evolution.prefix {F : ℝ → Total → Total}
    (e : Evolution m q pm k p D ρ M N F x₀ u₀ u f) (ps : 0 ≤ S) (le : S ≤ T) :
    Evolution m q pm k ps D ρ M N F x₀ u₀ (prefixHistory le u) f := by
  refine ⟨e.equation.prefix ps le,?_,fun t ht => e.box t (Icc_subset_Icc_right le ht)⟩
  let J := emission m q pm S e.equation.cont
  have eq (t : Window S) : prefixHistory le u t = forced u₀ (MaxwellGroup.extend ps (k.drive J)) t.val := by
    apply (e.field.equation ⟨t.val,Icc_subset_Icc_right le t.property⟩).trans
    unfold forced interaction
    dsimp only
    congr 2
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' := uIcc_subset_Icc ⟨le_rfl,ps⟩ t.property hs
    dsimp only [MaxwellGroup.extend]
    rw [projIcc_of_mem ps hs',projIcc_of_mem p (Icc_subset_Icc_right le hs')]
    rfl
  exact ⟨fun t => e.field.real ⟨t.val,Icc_subset_Icc_right le t.property⟩,eq,
    k.coupled_work ps u₀ J _ eq,k.coupled_gauss ps u₀ J _ eq⟩

def envelope (P : ℝ) (q : Fin 6 → ℝ) (k : MaxwellGroup.Kernel) (p : 0 ≤ T) (u : History T)
    (t : ℝ) := P + ∫ s in (0:ℝ)..t, ‖q‖ * ‖observedE k p u s‖

theorem prefix_envelope (le : S ≤ T) (u : History T) {ps : 0 ≤ S} :
    EqOn (envelope P q k ps (prefixHistory le u)) (envelope P q k p u) (Icc 0 S) := by
  intro t ht
  unfold envelope
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [prefix_observed (p:=p) le u (uIcc_subset_Icc ⟨le_rfl,ps⟩ ht hs)]

theorem Pulse.prefix (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (ps : 0 ≤ S) (le : S ≤ T) :
    Pulse (a.prefix le) h m pm k ps D δ R x₀ u₀ (prefixHistory le u) f := by
  refine ⟨r.evolution.prefix ps le,fun t ht => r.fuel t (Icc_subset_Icc_right le ht),
    fun t ht => ?_,fun t => r.constraints ⟨t.val,Icc_subset_Icc_right le t.property⟩⟩
  have g := r.location t (Icc_subset_Icc_right le ht)
  refine ⟨g.1,?_⟩
  change ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 (envelope P q k ps (prefixHistory le u) t) → f t z = 0
  rw [prefix_envelope (p:=p) le u ht]
  exact g.2

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
