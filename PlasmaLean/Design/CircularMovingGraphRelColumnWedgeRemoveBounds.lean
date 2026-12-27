/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemovePhysical

/-! # Bounded coefficients for the weak angular estimate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T u D C U M N : ℝ} {K : Set Space} {E B : ℝ × Space → Space}
  {m g h φ : Domain → ℝ} {A : Angular} {V : Domain → Point}

theorem ae_time (T : ℝ) (K : Set Space) : ∀ᵐ z ∂region T K, z.1 ∈ Icc 0 T :=
  Measure.quasiMeasurePreserving_fst.ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h)

theorem ae_space (T : ℝ) (k : IsCompact K) : ∀ᵐ z ∂region T K, z.2.1 ∈ K :=
  Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem k.measurableSet))

/-- Separate essential bounds suffice. There is no supremum estimate on
the momentum gradient or the angular derivative in this criterion. -/
theorem Data.bounded (k : IsCompact K) (c : Commutes A)
    (d : ∀ᵐ z ∂region T K, DifferentiableAt ℝ φ z)
    (v : AEStronglyMeasurable (fun z => (V z).2) (region T K))
    (a : AEStronglyMeasurable m (region T K))
    (b : AEStronglyMeasurable h (region T K))
    (p : AEStronglyMeasurable φ (region T K))
    (v' : ∀ᵐ z ∂region T K, ‖(V z).2‖ ≤ D)
    (a' : ∀ᵐ z ∂region T K, |m z| ≤ M)
    (b' : ∀ᵐ z ∂region T K, |h z| ≤ N)
    (p' : ∀ᵐ z ∂region T K, |φ z| ≤ U)
    (i : Integrable (stage V A m g h φ) (region T K)) :
    Data T K V A m g h φ := by
  refine ⟨k,c,d,v,a.mul p,b,⟨|(M*D+N)*U|,abs_nonneg _,?_⟩,i⟩
  filter_upwards [v',a',b',p'] with z x y w r
  exact (mul_le_mul (add_le_add (mul_le_mul y x (norm_nonneg _) ((abs_nonneg _).trans y)) w)
    r (abs_nonneg _) (by
      have := (abs_nonneg _).trans y
      have := (norm_nonneg _).trans x
      have := (abs_nonneg _).trans w
      positivity)).trans (le_abs_self _)

theorem Data.physical (k : IsCompact K) (c : Commutes A)
    (pu : 0 < u) (q : ℝ) (e : Measurable E) (j : Measurable B)
    (v : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖E (t,x)‖ + ‖B (t,x)‖ ≤ D)
    (a : AEStronglyMeasurable m (region T K))
    (b : AEStronglyMeasurable h (region T K))
    (a' : ∀ᵐ z ∂region T K, |m z| ≤ M)
    (b' : ∀ᵐ z ∂region T K, |h z| ≤ N)
    (d : ∀ z : Domain, z.2.2 ≠ 0 → DifferentiableAt ℝ φ z)
    (p : AEStronglyMeasurable φ (region T K))
    (p' : ∀ z, |φ z| ≤ U)
    (i : Integrable (stage (field u q E B) A m g h φ) (region T K)) :
    Data T K (field u q E B) A m g h φ := by
  refine bounded k c ((ae_momentum T K).mono d) (field_measurable pu q e j).aestronglyMeasurable
    a b p (D := ‖q‖ * D) ?_ a' b' (ae_of_all _ p') i
  filter_upwards [ae_time T K,ae_space T k] with z t x
  exact (field_size pu q z).trans (mul_le_mul_of_nonneg_left (v _ t _ x) (norm_nonneg _))

theorem stage_integrable
    (a : Integrable (fun z => m z * action V A φ z) (region T K))
    (b : Integrable g (region T K))
    (p : AEStronglyMeasurable φ (region T K))
    (p' : ∀ᵐ z ∂region T K, |φ z| ≤ U)
    (i : Integrable (fun z => h z * ‖grad φ z‖) (region T K)) :
    Integrable (stage V A m g h φ) (region T K) :=
  (a.add (b.mul_bdd p p')).add i

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
