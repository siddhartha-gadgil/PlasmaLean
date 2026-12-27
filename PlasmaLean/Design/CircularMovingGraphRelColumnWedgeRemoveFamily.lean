/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemoveWeak

/-! # Six-component weak inequality on the full phase space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

def iterated (T : ℝ) (K : Set Space) (f : Domain → ℝ) :=
  ∫ t in Ioc 0 T, ∫ x in K, ∫ p, f (t,x,p)

variable {T J : ℝ} {K : Set Space}

theorem iterated_eq {f : Domain → ℝ} (i : Integrable f (region T K)) :
    iterated T K f = ∫ z, f z ∂region T K := by
  unfold region at i
  rw [iterated,region,integral_prod _ i]
  apply integral_congr_ae
  filter_upwards [i.prod_right_ae] with t ht
  exact (integral_prod _ ht).symm

theorem Data.iterated_limit {V : Domain → Point} {A : Angular} {m g h φ : Domain → ℝ}
    (a : Data T K V A m g h φ) :
    Tendsto (fun b => iterated T K (stage V A m g h (mask b φ))) (𝓝[>] 0)
      (𝓝 (iterated T K (stage V A m g h φ))) := by
  obtain ⟨_,_,q⟩ := a.quadratic
  rw [iterated_eq a.integrable]
  apply a.limit.congr'
  filter_upwards [self_mem_nhdsWithin] with b l
  exact (iterated_eq (q b l).1).symm

variable {V : Fin 6 → Domain → Point} {A : Fin 6 → Angular}
  {m g h φ : Fin 6 → Domain → ℝ}

def total (T : ℝ) (K : Set Space) (V : Fin 6 → Domain → Point) (A : Fin 6 → Angular)
    (m g h φ : Fin 6 → Domain → ℝ) :=
  ∑ i, iterated T K (stage (V i) (A i) (m i) (g i) (h i) (φ i))

theorem family_limit
    (a : ∀ i, Data T K (V i) (A i) (m i) (g i) (h i) (φ i)) :
    Tendsto (fun b => total T K V A m g h (fun i => mask b (φ i))) (𝓝[>] 0)
      (𝓝 (total T K V A m g h φ)) :=
  tendsto_finsetSum _ fun i _ => (a i).iterated_limit

/-- One common puncture can be used in all six species. In particular this
passes the inequality without assuming any species-by-species inequality. -/
theorem family_uncut
    (a : ∀ i, Data T K (V i) (A i) (m i) (g i) (h i) (φ i))
    (j : ∀ᶠ b in 𝓝[>] 0, J ≤ total T K V A m g h (fun i => mask b (φ i))) :
    J ≤ total T K V A m g h φ :=
  ge_of_tendsto (family_limit a) j

theorem family_with_cost {cost : ℝ → ℝ}
    (a : ∀ i, Data T K (V i) (A i) (m i) (g i) (h i) (φ i))
    (e : Tendsto cost (𝓝[>] 0) (𝓝 J))
    (j : ∀ᶠ b in 𝓝[>] 0, cost b ≤ total T K V A m g h (fun i => mask b (φ i))) :
    J ≤ total T K V A m g h φ :=
  le_of_tendsto_of_tendsto e (family_limit a) j

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
