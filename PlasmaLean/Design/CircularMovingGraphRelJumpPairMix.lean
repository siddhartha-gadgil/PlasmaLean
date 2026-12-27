/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelJumpPairFlight
public import PlasmaLean.Design.CircularMovingGraphRelJumpQuotient

/-! # Compatible kinetic solutions in both phase norms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open Burn.Rel.Flight Burn.Rel.Flight.Species
open scoped ENNReal RealInnerProductSpace NNReal

theorem compatible_mix (Y : Law Species.μ) :
    Compatible (fun _ => Y.mix 1) (fun _ => Y.mix 2) := by
  intro _ x y h
  filter_upwards [Y.mix_ae 1 x,Y.mix_ae 2 y,
    ae_all_iff.mpr fun k => (Y.mp k).quasiMeasurePreserving.ae h] with z a b d
  rw [a,b]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => d k)

theorem compatible_generator (Y : Law Species.μ) (δ : ℝ) :
    Compatible (fun _ => Y.generator 1 δ) (fun _ => Y.generator 2 δ) := by
  intro _ x y h
  filter_upwards [Y.generator_ae 1 δ x,Y.generator_ae 2 δ y,h,
    ae_all_iff.mpr fun k => (Y.mp k).quasiMeasurePreserving.ae h] with z a b c d
  rw [a,b,c,Finset.sum_congr rfl (show ∀ k ∈ Finset.univ,
    x (Y.phase k z) = y (Y.phase k z) from fun k _ => d k)]

variable {F A : ℝ → Total → Total} {G B : ℝ → Square → Square}

theorem Compatible.add (h : Compatible F G) (r : Compatible A B) :
    Compatible (fun t x => F t x + A t x) (fun t y => G t y + B t y) := by
  intro t x y e
  exact (Lp.coeFn_add _ _).trans (((h t x y e).add (r t x y e)).trans
    (Lp.coeFn_add _ _).symm)

theorem Compatible.scale (h : Compatible F G) (c : ℝ) :
    Compatible (fun t x => c • F t x) (fun t y => c • G t y) := by
  intro t x y e
  filter_upwards [Lp.coeFn_smul c (F t x),Lp.coeFn_smul c (G t y),h t x y e] with z a b d
  rw [a,b,Pi.smul_apply,Pi.smul_apply,d]

theorem Compatible.comp (h : Compatible F G) (r : Compatible A B) :
    Compatible (fun t x => F t (A t x)) (fun t y => G t (B t y)) :=
  fun t x y e => h t _ _ (r t x y e)

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump
