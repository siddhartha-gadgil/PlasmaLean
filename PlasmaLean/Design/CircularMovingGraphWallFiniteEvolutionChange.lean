/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionPath

/-! # Changing comparison charts at a single time -/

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

variable {R P : ℝ → Space ≃ₜ Space} {T Φ χ : Space ≃ₜ Space} {V : Space → Space}

def Keeps (D : Set Space) (Φ χ : Space ≃ₜ Space) :=
  ∀ x ∈ D, ∀ r ∈ Icc (0:ℝ) 1, Φ.symm (Relative.blend Φ χ (r,x)) ∈ D

theorem change (w : Chart W V Φ) (z : Relative.Small W χ) (k : Keeps D Φ χ)
    (c : ContDiff ℝ 2 (T.trans χ.symm)) (same : T '' D = χ '' D)
    (h : Linked D id ⇑(T.trans χ.symm)) : Linked D id ⇑(T.trans Φ.symm) := by
  obtain ⟨_,g,_⟩ := z
  have m : Endpoint.Step D (T.trans χ.symm) (T.trans Φ.symm) := by
    refine ⟨fun p => Φ.symm (Relative.blend Φ χ (p.1,(T.trans χ.symm) p.2)),
      w.backward.comp ((Relative.smooth w g).comp
        (contDiff_fst.prodMk (c.comp contDiff_snd))),?_,?_,?_⟩
    · funext x
      simp
    · funext x
      simp
    intro r hr x hx
    exact k _ (keep same ▸ mem_image_of_mem (T.trans χ.symm) hx) r hr
  exact .trans _ _ _ h (.rel _ _ m)

/-- The residual diffeomorphism can move particles by an arbitrary
distance inside their cell. Its displacement is finite by compactness. -/
def Compared (D : Set Space) (T : Space ≃ₜ Space) :=
  (∃ η, Slip D η T) ∧ Linked D id ⇑T

theorem compare (r : Endpoint.Retreat D) (cp : IsCompact (closure D)) (ki : IsCompact I)
    (k : IsPreconnected I) (hs : 0 ∈ I) (ht : t ∈ I) (c : Regular R) (f : Regular P)
    (w : ∀ s ∈ I, Chart W (displacement R s) (R s))
    (a : P 0 = Homeomorph.refl _) (b : R 0 = Homeomorph.refl _)
    (same : ∀ s ∈ I, P s '' D = R s '' D) (p : Oriented P t D)
    (g : Chart W V Φ) (z : Relative.Small W (R t)) (move : Keeps D Φ (R t))
    (img : R t '' D = Φ '' D) : Compared D ((P t).trans Φ.symm) := by
  let T := (P t).trans Φ.symm
  have l := path r cp ki k hs ht c f w a b same
  have m : ContDiff ℝ 2 T := slice f g t
  obtain ⟨η,h⟩ := cp.exists_bound_of_continuousOn
    (T.continuous.sub continuous_id).continuousOn
  refine ⟨⟨η,m,keep ((same t ht).trans img),?_,fun x hx => h x (subset_closure hx)⟩,
    change g z move (slice f (w t ht) t) (same t ht) l⟩
  intro x hx
  have eq : T.trans Φ = P t := Homeomorph.ext fun _ => Φ.apply_symm_apply _
  have j : 0 < (fderiv ℝ (P t) x).det := p x hx
  rw [← eq,Euler.det_comp (m.of_le (by norm_num)) (g.smooth.of_le (by norm_num)),g.jac] at j
  exact pos_of_mul_pos_right j (g.pos _).le

end Chain

end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
