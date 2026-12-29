/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteCauchyLimitStep

/-! # Recovering time derivatives without temporal interpolation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic

open Fields Vacuum MeasureTheory Filter Metric Set Topology
open scoped ContDiff


namespace Limit

variable {ι : Type} [Fintype ι] {A : Coeff ι} {f : Profile ι}
variable {T C h t s : ℝ} {x y : Space} {u : ℤ → Profile ι}

/-- Pointwise convergence of sampled values and joint convergence of the
sampled rates suffice. The estimate includes increments across the initial
time, with the explicit Euler step taken in opposite directions. -/
theorem time_deriv {z v : ℝ → ℤ → ℝ} {g : ℝ → ℝ} {b : ℝ}
    (e : ∀ᶠ h in fine, Evolves h (z h) (v h))
    (c : ∀ᶠ s in 𝓝 t, Tendsto (fun h => z h (index h s)) fine (𝓝 (g s)))
    (d : Tendsto (fun p : ℝ × ℝ => v p.1 (index p.1 p.2)) (fine ×ˢ 𝓝 t) (𝓝 b)) :
    HasDerivAt g b t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨F,hF,V,hV,w⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp d ε he)
  obtain ⟨l,u,ht,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  filter_upwards [c,isOpen_Ioo.mem_nhds ht] with s cs hs
  rw [Real.norm_eq_abs,smul_eq_mul,Real.norm_eq_abs]
  have a := (node_fixed s).sub (node_fixed t)
  apply le_of_tendsto_of_tendsto
    (((cs.sub c.self_of_nhds).sub (a.mul_const b)).abs) (a.abs.const_mul ε)
  filter_upwards [e,mesh_pos,hF,(node_fixed s) (isOpen_Ioo.mem_nhds hs),
    (node_fixed t) (isOpen_Ioo.mem_nhds ht)] with h eh ph fh sh th
  refine eh.estimate ordConnected_Ioo ?_ th sh
  intro j hj
  have q : dist (v h (index h (node h j))) b < ε := w (a := (h,node h j)) ⟨fh,sub hj⟩
  rw [index_node ph,Real.dist_eq] at q
  exact q.le

end Limit
end PlasmaLean.Circular.Construction.Flow.Persist.Hyperbolic
