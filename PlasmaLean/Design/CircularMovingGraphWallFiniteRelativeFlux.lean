/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteRelativePeriod

/-! # Independence of the transported flux constraints from the interior lift -/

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

namespace Relative

open WallVacuum

variable {D W O : Set Space} {B V X Y Z L : Space → Space} {Φ χ : Space ≃ₜ Space}
    {U : Space → Space} {E : Plane → Space} {r t : ℝ} {x : Space}

theorem pushed (m : MeasurableSet D) (w : Small W Φ)
    (l : EqOn L Y (Φ '' D)) (b : EqOn X B D) :
    (∫ x in Φ '' D, ⟪pushField Φ B x,Y x⟫) = Endpoint.period D L X Φ := by
  obtain ⟨V,g,_⟩ := w
  rw [push_pair m (g.smooth.of_le (by norm_num)) (g.backward.of_le (by norm_num))]
  apply setIntegral_congr_fun m
  intro x hx
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_right,l (mem_image_of_mem _ hx),b hx,real_inner_comm]

theorem gap_same {R S : ℝ → ℝ → ℝ} (w : Small W Φ) (z : Small W χ)
    (e : EqOn Φ χ (range (torusMap R S))) :
    Φ '' (W \ core R S) = χ '' (W \ core R S) := by
  have a := cell w z e
  obtain ⟨_,c,_⟩ := w
  obtain ⟨_,d,_⟩ := z
  rw [gap_image c,gap_image d,a]

variable {R S : ℝ → ℝ → ℝ}

theorem moments (w : Small W Φ) (z : Small W χ) (e : EqOn Φ χ (range (torusMap R S)))
    (s : Side (W \ core R S) B)
    (emb : EmbeddedTorus R S) (op : IsOpen (core R S)) (cp : IsCompact (closure (core R S)))
    (cw : IsCompact (closure W)) (sub : core R S ⊆ W)
    (test : ClosedTest (closure (Φ '' (W \ core R S))) Y) :
    (∫ x in Φ '' (W \ core R S), ⟪pushField Φ B x,Y x⟫) =
    (∫ x in χ '' (W \ core R S), ⟪pushField χ B x,Y x⟫) := by
  obtain ⟨Ω,g,r,k,closed⟩ := test
  obtain ⟨L,a,_,ha⟩ := cut_regular (moved_compact Φ s.cp) g r (by norm_num) k
  obtain ⟨Ω',g',r',k'⟩ := s.ext
  obtain ⟨X,b,_,hb⟩ := cut_regular s.cp g' r' (by norm_num) k'
  have l : EqOn L Y (Φ '' (W \ core R S)) := fun x hx => (ha x (subset_closure hx)).eq_of_nhds
  have d : EqOn X B (W \ core R S) := fun x hx => (hb x (subset_closure hx)).eq_of_nhds
  have f := pushed s.md w l d
  have q := period w z e s emb op cp cw sub a b d (fun x hx => by
    rw [fieldCurl,(ha x (subset_closure hx)).fderiv_eq]
    exact closed x (r (subset_closure hx)))
  rw [gap_same w z e] at l
  exact f.trans (q.trans (pushed s.md z l d).symm)

/-- Small charts that carry each point of the outer plasma torus to
the same location prescribe the same physical vacuum constraints. -/
theorem allowed (w : Small W Φ) (z : Small W χ) (e : EqOn Φ χ (range (torusMap R S)))
    (s : Side (W \ core R S) B)
    (emb : EmbeddedTorus R S) (op : IsOpen (core R S)) (cp : IsCompact (closure (core R S)))
    (cw : IsCompact (closure W)) (sub : core R S ⊆ W)
    (a : Allowed (W \ core R S) Φ B Y) : Allowed (W \ core R S) χ B Y := by
  have eq := gap_same w z e
  refine ⟨eq ▸ a.1,?_⟩
  intro U h
  have m := moments w z e s emb op cp cw sub (eq.symm ▸ h : ClosedTest
    (closure (Φ '' (W \ core R S))) U)
  have k := (a.2 U (eq.symm ▸ h)).trans m
  rw [eq] at k
  exact k

end Relative
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
