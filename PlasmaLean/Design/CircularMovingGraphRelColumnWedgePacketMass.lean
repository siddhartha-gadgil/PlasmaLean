/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketPrice

/-! # Summing the six momentum balances in physical space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Packet
open Remove

variable {T C L R ε : ℝ} {m ν : Fin 6 → Domain → ℝ} {α : Fin 6 → ℝ}
variable {τ : Fin 6 → Domain → ℝ} {θ ξ ρ : ℝ → ℝ} {χ : Cone.Tangent → ℝ}
   {A B t : ℝ} {K : Set Space} {x : Space} {f : Cone.Box}

theorem row_int (w : Discrepancy T L C m) (u : Weight ν) (v : Weight τ)
    (i : Fin 6) (t : ℝ) (x : Space) :
    Integrable (row T m ν τ A θ ξ ρ χ i t x) :=
  ((w.fiber u i t x).const_mul _).add ((w.fiber v i t x).const_mul _)

theorem sum_row (w : Discrepancy T L C m) (u : Weight ν) (v : Weight τ)
    (t : ℝ) (x : Space) :
    (∑ i, ∫ y, row T m ν τ A θ ξ ρ χ i t x y) =
      -ξ t * (spatial ρ χ x * gap (boxOf w u) (t,x)) +
      A*θ t * transverse (boxOf w v) t x := by
  have e (i) : (∫ y, row T m ν τ A θ ξ ρ χ i t x y) =
      -ξ t * spatial ρ χ x * (∫ y, weighted T m ν i (t,x,y)) +
      A * θ t * Cone.beta (lateral x) * (∫ y, weighted T m τ i (t,x,y)) := by
    unfold row
    rw [integral_add ((w.fiber u i t x).const_mul _) ((w.fiber v i t x).const_mul _),
      integral_const_mul,integral_const_mul]
  simp_rw [e]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,transverse]
  change _ = -ξ t * (spatial ρ χ x * (boxOf w u).val t (x 2) (lateral x)) +
    A*θ t * (Cone.beta (lateral x) * (boxOf w v).val t (x 2) (lateral x))
  rw [val_eq,val_eq,← mul_assoc,← mul_assoc]
  rfl

def massRow (m ν τ : Fin 6 → Domain → ℝ) (T A : ℝ) (θ ξ ρ : ℝ → ℝ)
    (χ : Cone.Tangent → ℝ) (f : Cone.Box) (G : Fin 6 → ℝ)
    (i : Fin 6) (t : ℝ) (x : Space) :=
  (∫ y, row T m ν τ A θ ξ ρ χ i t x y) + G i * θ t * transverse f t x

theorem price_rows {P : Fin 6 → Domain → ℝ} {G : Fin 6 → ℝ}
    (w : Discrepancy T L C m) (u : Weight ν) (v : Weight τ)
    (p : 0 ≤ A) (q : ∀ i, 0 ≤ G i) (a : TimeTest T θ ξ)
    (c : Cone.NormalTest T ρ) (k : Cone.TangentTest χ)
    (z : tsupport (spatial ρ χ) ⊆ K) (wf : f.Wedge T)
    (i : ∀ i, Integrable (P i) (region T K))
    (j : ∀ t ∈ Ioc 0 T, ∀ x i, Integrable (fun y => P i (t,x,y)) →
      (∫ y, P i (t,x,y)) ≤ massRow m ν τ T A θ ξ ρ χ f G i t x) :
    (∑ i, iterated T K (P i)) ≤ (∫ t in Icc 0 T,
      timeRow θ ξ ρ χ (boxOf w u) (boxOf w v) f A (∑ i, G i) t) := by
  refine row_bound i (time_price a c k (wedge _ _) (wedge _ _) wf _ _) ?_
  have h₁ : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioc 0 T := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [h₁,(boxOf w v).wedge_bound (wedge _ _),f.wedge_bound wf] with t h d y b
  obtain ⟨g,j'⟩ := spatial_price (u := boxOf w u) a c k z p
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => q i)) d.1 y.1
  refine (integral_mono_ae (rows_integrable b) g ?_).trans j'
  filter_upwards [row_fibers b] with x hx
  refine (Finset.sum_le_sum fun i _ => j t h x i (hx i)).trans_eq ?_
  rw [spatialRow,← sum_row]
  simp only [massRow,Finset.sum_add_distrib,Finset.sum_mul]

end Wedge.Packet
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
