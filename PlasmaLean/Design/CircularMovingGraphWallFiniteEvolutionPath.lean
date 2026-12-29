/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionChain

/-! # Comparing material maps with the actual moving charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths}

namespace Chain

variable {R P : ℝ → Space ≃ₜ Space} {T Φ : Space ≃ₜ Space} {V : Space → Space}

theorem keep (same : T '' D = Φ '' D) :
    (T.trans Φ.symm) '' D = D := by
  change (Φ.symm ∘ T) '' D = D
  rw [Set.image_comp,same,Φ.image_symm,Φ.injective.preimage_image]

theorem slice (c : Regular P) (w : Chart W V Φ) (t : ℝ) :
    ContDiff ℝ 2 ((P t).trans Φ.symm) :=
  w.backward.comp (c.comp (contDiff_const.prodMk contDiff_id))

theorem path (r : Endpoint.Retreat D) (cp : IsCompact (closure D)) (ki : IsCompact I)
    (k : IsPreconnected I) (hs : 0 ∈ I) (ht : t ∈ I)
    (c : Regular R) (f : Regular P) (w : ∀ s ∈ I, Chart W (displacement R s) (R s))
    (a : P 0 = Homeomorph.refl _) (b : R 0 = Homeomorph.refl _)
    (same : ∀ s ∈ I, P s '' D = R s '' D) : Linked D id ⇑((P t).trans (R t).symm) := by
  let T := fun s => ⇑((P s).trans (R s).symm)
  have h : ContinuousOn (Function.uncurry T) (I ×ˢ closure D) := by
    rintro ⟨s,x⟩ ⟨i,_⟩
    have z := Relative.inverse c (Gap.positive (w s i) ((R s).symm (P s x)))
    rw [(R s).apply_symm_apply] at z
    exact (z.continuousAt.comp (x:=(s,x)) (continuous_fst.prodMk f.continuous).continuousAt
      ).continuousWithinAt
  have g : T 0 = id := by unfold T; rw [a,b]; rfl
  rw [← g]
  exact continuous_path r cp h (fun s i => slice f (w s i) s)
    (fun s i => mapsTo_iff_image_subset.mpr (keep (same s i)).le) ki k hs ht

end Chain

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
