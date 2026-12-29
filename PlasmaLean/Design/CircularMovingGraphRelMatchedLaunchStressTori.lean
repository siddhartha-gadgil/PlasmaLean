/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressBulk

/-! # The two fixed embedded magnetic tori survive the matched smoothing -/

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

theorem faces_compact (v : Device τ β) : IsCompact (faces v) :=
  (v.v.dom.ci.of_isClosed_subset isClosed_frontier frontier_subset_closure).union
    (v.v.dom.co.of_isClosed_subset isClosed_frontier frontier_subset_closure)

def quiet (v : Device τ β) (r : ℝ) :=
  inside v \ cthickening r (faces v)

theorem quiet_open (v : Device τ β) (r : ℝ) : IsOpen (quiet v r) :=
  v.v.dom.oi.sdiff isClosed_cthickening

theorem quiet_eq (v : Device τ β) (p : 0 < r) :
    EqOn (v.v.field v.H) (Residual.field v r) (quiet v r) := by
  intro x hx
  rw [Residual.field,Pi.add_apply,unchanged (v:=v) (x:=x) p
    (fun t => hx.2 (thickening_subset_cthickening r _ t)),
    selfField,Pi.sub_apply,sub_add_cancel]

theorem quiet_contains (v : Device τ β) {T : Set Space} (c : IsCompact T) (i : T ⊆ inside v) :
    ∃ ε > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) ε, T ⊆ quiet v r := by
  have m : faces v ⊆ Tᶜ := by
    intro x hx t
    rcases hx with h|h
    · exact h.2 (mem_interior_iff_mem_nhds.mpr (v.v.dom.oi.mem_nhds (i t)))
    exact h.2 (mem_interior_iff_mem_nhds.mpr (v.v.dom.oo.mem_nhds (v.v.dom.nested (i t))))
  obtain ⟨ε,p,d⟩ := (faces_compact v).exists_cthickening_subset_open c.isClosed.isOpen_compl m
  exact ⟨ε,p,fun _ h _ ht => ⟨i ht,fun q => d (cthickening_mono h.2 _ q) ht⟩⟩

theorem quiet_smooth (v : Device τ β) (p : 0 < r) :
    ContDiffOn ℝ 1 (Residual.field v r) (quiet v r) :=
  (((v.vac.contDiffOn.mono sdiff_subset).of_le
    (by norm_num : (1:WithTop ℕ∞) ≤ 2))).congr (quiet_eq v p).symm

theorem torus_transfer (p : 0 < r) {R z : ℝ → ℝ → ℝ} {s : InteriorSeed v.poly}
    (t : s.RealizedTorus (v.v.field v.H) R z) (h : range (torusMap R z) ⊆ quiet v r) :
    s.RealizedTorus (Residual.field v r) R z := by
  refine {t with field := {t.field with flow := ?_}}
  intro θ φ
  obtain ⟨q,hq⟩ := t.field.flow θ φ
  refine ⟨q,?_⟩
  change HasDerivAt _ (q • Residual.field v r (torusMap R z (θ,φ))) 0
  rw [← quiet_eq v p (h (mem_range_self (θ,φ)))]
  exact hq

theorem transform (p : 0 < r)
    (a : range (torusMap v.pair.R v.pair.z) ⊆ quiet v r)
    (b : range (torusMap v.pair.S v.pair.w) ⊆ quiet v r)
    (μ φ ψ : ℝ) (m : 0 < μ) :
    EmbeddedCurrentFreeTransform μ (Residual.field v r)
      {⟨v.pair.R,v.pair.z,v.u₁.ι,φ⟩,⟨v.pair.S,v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3) := by
  apply transform_local (v.pair.current μ φ ψ m)
  intro d hd z
  apply (quiet_eq v p).eventuallyEq_of_mem
  apply (quiet_open v r).mem_nhds
  rcases hd with rfl|h
  · exact a (mem_range_self z)
  have j : d = ⟨v.pair.S,v.pair.w,v.u₂.ι,ψ⟩ := h
  subst d
  exact b (mem_range_self z)

end LaunchStress

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
