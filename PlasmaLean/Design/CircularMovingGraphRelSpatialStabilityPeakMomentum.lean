/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakPropagate
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakLeg

/-! # Momentum support from integrated electric work on subluminal paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace PathCap

variable {v : ℝ≥0} {T t s P W L : ℝ} {D H : Flight.Field}
    {γ : ℝ → Space} {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i}
    {ρ δ M N : ℝ} {G : ℝ → Cell → Cell} {rate : Fin 6 → ℝ → ℝ}
    {x₀ : Total} {f : ℝ → Total}


theorem Budget.transport (u : Budget v D T W) (pm : ∀ i, 0 < m i)
    (c : Slow m (P+‖q‖*W+1) v) (H : Flight.Field)
    (ps : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (w : Total)
    (b : Supported (radius v D q P s) w) :
    Supported (radius v D q P t) (Species.transport m q pm D H 1 s t w) := by
  filter_upwards [transport_ae m q pm D H 1 s t w,
    (Species.preserves m q pm D H t s).quasiMeasurePreserving.ae b] with z e g i
  rw [e,Function.comp_apply]
  apply g
  intro j
  rw [mem_closedBall_zero_iff] at j i
  have k := u.carry pm c H (run m q pm D H t s z) ps st ht j
  simp only [run,Prod.mk.eta,Driver.compose,Driver.start] at k
  exact i k

theorem Budget.moves (u : Budget v D T W) (pm : ∀ i, 0 < m i)
    (c : Slow m (P+‖q‖*W+1) v) (H : Flight.Field) (a : Source q T ρ M N P G)
    (h : ∀ i, Measurable (rate i)) (d : 0 < δ) :
    Moves (Species.transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) (radius v D q P) T
      (a.K+‖δ⁻¹ • (multi h δ).mix 1‖₊) := by
  have g := RelFiber.lift_gain ENNReal.one_ne_top a.joint a.lip a.zero T
  let Z := δ⁻¹ • (multi h δ).mix 1
  refine ⟨(a.bounded h d).loss,streaming m q pm D H,
    ⟨g.joint.add (Z.continuous.comp continuous_snd),fun t ht => (g.lip t ht).add Z.lipschitzWith⟩,
    ?_,fun _ _ => u.transport pm c H⟩
  intro s hs
  exact supported_gain a h (measurable_const.add (measurable_const.mul (u.meas hs)))
    (fun x => (u.radius_range hs x).1) hs

theorem Budget.momentum (u : Budget v D T W) (pm : ∀ i, 0 < m i)
    (c : Slow m (P+‖q‖*W+1) v) (H : Flight.Field) (a : Source q T ρ M N P G)
    (h : ∀ i, Measurable (rate i)) (d : 0 < δ)
    (start : ∀ᵐ y ∂Species.ν, y.2.2 ∉ closedBall 0 P → x₀ y = 0)
    (sol : Solves (Species.transport m q pm D H 1) (ρ+δ⁻¹) (a.gain h δ) x₀ T f) (ht : t ∈ Icc 0 T) :
    ∀ᵐ z ∂Species.ν, z.2.2 ∉ closedBall 0 (P+‖q‖*W) → f t z = 0 := by
  have a₀ : Supported (radius v D q P 0) x₀ := by
    filter_upwards [start] with z j hp
    exact j (fun k => hp (closedBall_subset_closedBall
      (u.radius_range ⟨le_rfl,ht.1.trans ht.2⟩ _).1 k))
  have b := (u.moves pm c H a h d).propagate sol a₀
    (fun _ l => measurable_const.add (measurable_const.mul (u.meas l))) ht
  filter_upwards [b] with z h hp
  exact h (fun k => hp (closedBall_subset_closedBall (u.radius_range ht _).2 k))

end PathCap
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
