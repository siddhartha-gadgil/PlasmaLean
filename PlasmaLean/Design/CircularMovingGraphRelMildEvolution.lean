/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildPositive
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesMomentumBound

/-! # Self-consistent kinetic evolution on a prescribed phase box -/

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

theorem preserves_box (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : History T) :
    Preserves (flights m q pm k p D r u) := by
  intro s t M f b
  have z := (Species.preserves m q pm (E k p u) (B k p D u) t s).quasiMeasurePreserving.ae b
  filter_upwards [transport_ae m q pm (E k p u) (B k p D u) r s t f,z] with y h g
  change transport m q pm (E k p u) (B k p D u) r s t f y ∈ _
  rw [h]
  exact g

variable {M N ρ R P : ℝ} {K : ℝ≥0} {F : ℝ → Total → Total} {x₀ : Total} {a : Space}

theorem clip_off {Q : Phase → Prop} {f : Total}
    (h : ∀ᵐ z ∂ν, Q z → f z = 0) (M : ℝ) :
    ∀ᵐ z ∂ν, Q z → clip M f z = 0 := by
  filter_upwards [h,clip_ae M f] with z e j
  intro q
  rw [j,Function.comp_apply,e q,bound_zero]

theorem Local.extend (l : Local F T) (M N : ℝ) : Local (extendGain p M N F) T := by
  intro t ht a r w h
  rw [extend_eq p ht]
  exact l t ht a r _ (clip_off h _)

theorem extend_momentum (l : MomentumLocal P T F) (M N : ℝ) :
    MomentumLocal P T (extendGain p M N F) := by
  intro t ht r hr w h
  rw [extend_eq p ht]
  exact l t ht r hr _ (clip_off h _)

def emission {f : ℝ → Total} (T : ℝ) (c : Continuous f) : Currents T :=
  ContinuousMap.comp ⟨current m q pm,(current m q pm).continuous⟩ (track T c)

/-- All equations refer to the same nonnegative densities. The field
is regularized in space. The gain on the solution is the original gain. -/
structure Evolution (ρ M N : ℝ) (F : ℝ → Total → Total) (x₀ : Total)
    (u₀ : MaxwellGroup.State) (u : History T) (f : ℝ → Total) : Prop where
  equation : Solves (flights m q pm k p D 1 u) ρ F x₀ T f
  field : k.Solution p u₀ (fun _ => emission m q pm T equation.cont) u
  box : ∀ t ∈ Icc 0 T, Box (M+t*N) (f t)

variable {u₀ : MaxwellGroup.State}

theorem Safe.coupled (b : Safe F K T ρ M N)
    (l : Local F T) (j : MomentumLocal P T F)
    (off : ∀ᵐ z ∂ν, z.1 ∉ closedBall a R → x₀ z = 0)
    (out : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 P → x₀ z = 0)
    (init : Box M x₀) (real : RealState u₀) :
    ∃ u f, Evolution m q pm k p D ρ M N F x₀ u₀ u f ∧
      ∀ t ∈ Icc 0 T, (∀ᵐ z ∂ν, z.1 ∉ closedBall a (R+t) → f t z = 0) ∧
        ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0
          (P + ∫ s in (0:ℝ)..t, ‖q‖ * ‖observedE k p u s‖) → f t z = 0 := by
  have g := b.extend p
  have L := l.extend p M N
  obtain ⟨u,y,e⟩ := Mild.coupled m q pm k p D g b.loss L off real
  have b' := b.original p (streams m q pm k p D 1 ENNReal.one_ne_top u)
    (preserves_box m q pm k p D 1 u) init e
  refine ⟨u,_,⟨b'.1,⟨y.real,y.equation,y.balance,y.constraints⟩,b'.2⟩,?_⟩
  intro t ht
  exact ⟨(response_location m q pm k p D g b.loss L off u ⟨t,ht⟩).1,
    momentum_history m q pm k p u D b.loss g (extend_momentum p j M N) out e ht⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
