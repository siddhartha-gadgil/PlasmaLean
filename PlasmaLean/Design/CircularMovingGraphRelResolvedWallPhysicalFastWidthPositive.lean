/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWidthCritical
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltTritiumEdgeCap

/-! # A nonzero width obstruction for the actual pressure sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

/-- A dipole identically zero on all species would give the zero current at
this point, by the exact first moment equation. -/
theorem dipole_witness (m : Mixture) (q : ℝ) (d : Data) (x : Space)
    (pq : 0 < q) (pl : 0 < d.scale x) (pp : 0 ≤ d.pressure x + thirdTrace (d.stress x))
    (n : d.current x ≠ 0) : ∃ p, dipole m q d p ≠ 0 := by
  by_contra! h
  let f := fun j => m.profile q (d.scale x) (d.pressure x) j (d.stress x)
  have b (i : Fin 6) (p : Space) : (f (d.current x)).val (i,p) = (f 0).val (i,p) :=
    sub_eq_zero.mp (h (x,i,p))
  have j : f (d.current x) = f 0 := by
    have e₀ : (f (d.current x)).D = (f 0).D := funext (b 0)
    have e₁ : (f (d.current x)).T = (f 0).T := funext (b 1)
    have e₂ : (f (d.current x)).E = (f 0).E := funext (b 2)
    exact (show ∀ F G : Densities, F.D = G.D → F.T = G.T → F.E = G.E → F = G from by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl rfl
      rfl) _ _ e₀ e₁ e₂
  have a := (moments m (d.stress x) (d.current x) pq pl pp).current (d.current x)
  have c := (moments m (d.stress x) 0 pq pl pp).current (d.current x)
  unfold f at j
  rw [j,c,inner_zero_left] at a
  exact n (inner_self_eq_zero.mp a.symm)

def reference (J : Gaps u) (r : ℝ) (S : Ray.MatrixField) :=
  ((J.input S).sources r 32 28.8).data

def threshold (J : Gaps u) (z : Zone a c N) (q : ℝ) (r : ℝ) (S : Ray.MatrixField) :=
  critical (calibrated z) q (reference J r S) r

theorem nonzero_current (J : Gaps u) (S : Ray.MatrixField) (p : 0 < r) :
    ∃ x, (reference J r S).current x ≠ 0 := by
  obtain ⟨a,n,e⟩ := Onset.Tritium.radial_point v
  obtain ⟨_,_,_,_,E,_,_,t⟩ := e.oblique u
  obtain ⟨_,⟨x,i,j⟩,h⟩ := e.cap u t p
  refine ⟨x,?_⟩
  intro g
  have y := h x i j
  change 0 < ⟪E,(reference J r S).current x⟫ at y
  rw [g,inner_zero_right] at y
  exact (lt_irrefl _ y)

theorem positive (f : Fits (calibrated z) q (reference J r S) r w)
    (p : 0 < r) (a : 0 < w) (pq : 0 < q)
    (h : Valid r R 1 32 28.8 M (J.input S)) (s : r < R)
    (δ : maximum 32 28.8 M * r ≤ 1/2) :
    0 < threshold J z q r S := by
  obtain ⟨x,d⟩ := nonzero_current J S p
  have k := h.layers p s one_pos (by norm_num) (by norm_num)
  have u := k.nonneg (minimum_pos (by norm_num) (by norm_num)) x
  have l := (cold_range (k.unit x)).1
  have t := (div_nonneg u zero_le_two).trans (Moments.positive_pressure u δ (S:=S x)
    (fun X => by have b := k.stress x X; rw [div_one] at b; exact b))
  obtain ⟨_,w⟩ := dipole_witness (calibrated z) q (reference J r S) x pq l t d
  exact f.positive p a _ w

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
