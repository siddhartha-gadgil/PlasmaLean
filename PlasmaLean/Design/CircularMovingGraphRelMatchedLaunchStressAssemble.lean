/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressInitial

/-! # From a corrected pressure tensor to the complete physical launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Kernel Average InnerProductSpace
open Fields.QSRank Vacuum RelBackground
open Mild.Pulse.Spatial
open PhaseData Forms Contract PolynomialField Design.RationalStellarator
namespace LaunchStress
open Mollifier Mollifier.Residual
variable {τ β : ℝ} {v : Device τ β} {r w L M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
variable {P : Profiles J} {x : Space}
variable {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

variable {W : Set Space} {R : ℝ}

theorem assemble (h : LaunchResult J z q w L Rₘ C K D S) (p : 0 < w) (l : 0 < L)
    (m : 0 < M) (j : M * (w/L) ≤ 1/2) (b : 0 < D) (s : Correction J (w/L) M S)
    (t : Tubes P (w/L)) (f : ∀ x ∉ W, S x = 0)
    (g : ∀ x ∈ closure v.W, ∀ e, fieldDiv (fun y => S y e) x = -⟪P.total (w/L) x,e⟫)
    (i : thickening (w/L) (faces v) ⊆ W)
    (o : Rolling (outsideRegion v) R) (n : w/L ≤ R) (a : Protected v (w/L)) :
    Initial v z W q w L Rₘ (C*K) D M (launch z q (J.state w L S)) := by
  obtain ⟨d,u⟩ := h.seeds
  have moments := physical_moments d p l s
  have low := trace_lower d p l s m j
  refine ⟨l,p,fun j => (d.smooth j).smooth,d.compact,d.support,gas_contained t l,d.cap,
    ⟨d.total,d.law,u⟩,h.regular,h.solenoidal,fun _ hx => vessel_magnetic p l hx,
    fun x => (moments x).1,fun x => (moments x).2.1,fun x => (moments x).2.2.1,
    fun _ hx => balance d p l s t g hx,low,?_,fun x => (physical_anisotropy d p l s m j x).2.2,
    ?_,?_,a,a.scaled l⟩
  · intro x
    constructor
    · intro hx
      have e : w ≤ L*R := (div_le_iff₀ l).mp n |>.trans_eq (mul_comm _ _)
      have y := (Mollifier.support (o.expand l) p e).mp hx
      exact (mul_pos (by norm_num : (0:ℝ) < 43.2) y).trans_le (low x)
    intro e
    exact Classical.byContradiction fun q => e.ne' (trace_in_gas d q)
  · intro x hx
    obtain ⟨y,k⟩ := h.off x hx
    exact ⟨y,(moments x).2.2.1.trans k,(off_agreement h p l b hx).1⟩
  intro x hx
  have q : x ∉ thickening w (expand L (faces v)) := by
    rw [expand_layer l]
    exact fun c => hx (i c)
  exact (off_agreement h p l b q).2 (f _ hx)

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
