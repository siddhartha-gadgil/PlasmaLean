/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularField

/-! # Joint field and angular estimates on a short interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {D H : ℕ → Flight.Field} {I : Space → Space} {η : ℝ} {γ : ℕ → ℝ}
    {α : Fin 6 → ℝ} {ψ : Phase → ℝ}

variable {r : Preparation} {c e R C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} (l : SpatialLaunch x e R C K Ω W)
  (hp : ∀ i, 0 ≤ α i)
include l hp


theorem FieldLimit.background (h : FieldLimit D H I) (p : 0 < η) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := angular x e W rate
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ∀ s ∈ Icc (0:ℝ) τ, ∀ u ∈ Ioc (0:ℝ) τ,
      Bound (X u - launch x e W) η ∧
      Bound (advect e ((D n).val s) ((H n).val s) (X u) -
        advect e 0 I (launch x e W)) η := by
  intro rate X
  obtain ⟨A,_,a⟩ := angular_cylinder l
  obtain ⟨B,_,b⟩ := derivative_uniform l
  obtain ⟨τ,r,j⟩ := h.advective e A R B (half_pos p)
  obtain ⟨d,v,k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((static_near l hp h.1 (half_pos p)).and (angular_near l hp p))
  refine ⟨min τ d,⟨lt_min r.1 v,(min_le_left ..).trans r.2⟩,?_⟩
  filter_upwards [j] with n q s hs u hu
  have u' : u ∈ Ioc (0:ℝ) d := ⟨hu.1,hu.2.trans (min_le_right ..)⟩
  have m := q s ⟨hs.1,hs.2.trans (min_le_left ..)⟩ (X u) (angular_test l hp hu.1)
    (fun z h => (a _ _ z h).2) (b α hp u hu.1.le)
  obtain ⟨f,y⟩ := k u'
  refine ⟨y,?_⟩
  simpa only [X,rate,sub_add_sub_cancel,add_halves] using m.add f

theorem endpoint_shift {t δ : ℝ} (p : 0 < η) (a : 0 < t) (b : 0 < δ) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := angular x e W rate
    ∃ ε ∈ Ioc (0:ℝ) δ, Bound (X ε - launch x e W) (t*η) ∧
      Bound (X (t+ε) - X t) (t*η) := by
  have m := mul_pos a p
  exact ((eventually_mem_set.mpr (Ioc_mem_nhdsGT b)).and
    ((angular_near l hp m).and (angular_right l hp m t a.le))).exists

theorem FieldLimit.prepare (h : FieldLimit D H I) (p : 0 < η)
    (j : Annular ψ) (g : ∀ n, 0 < γ n) (tend : Tendsto γ atTop (𝓝 0)) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := angular x e W rate
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) τ,
      ∃ ε > (0:ℝ), Bound (X ε - launch x e W) (t*η) ∧
        Bound (X (t+ε) - X t) (t*η) ∧
        ∀ᶠ n : ℕ in atTop, ∀ s ∈ Ioo (0:ℝ) t,
          let A := advect e ((D n).val s) ((H n).val s)
          Bound (X (s+ε) - launch x e W) η ∧ Bound (s • ψ) η ∧
          Bound (jump rate (γ n) (X (s+ε)) - speed x e W rate (s+ε)) η ∧
          Bound (A (X (s+ε)) - advect e 0 I (launch x e W)) η ∧
          Bound (s • (jump rate (γ n) ψ - A ψ)) η := by
  intro rate X
  obtain ⟨δ,d,a⟩ := h.background l hp p
  obtain ⟨T,n,b⟩ := h.corrector e p j hp g
  refine ⟨min T (δ/2),⟨lt_min n.1 (half_pos d.1),(min_le_left ..).trans n.2⟩,?_⟩
  intro t ht
  obtain ⟨ε,r,u,v⟩ := endpoint_shift l hp p ht.1 (half_pos d.1)
  refine ⟨ε,r.1,u,v,?_⟩
  have k : Tendsto γ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tend,Eventually.of_forall g⟩
  filter_upwards [a,b,k.eventually (mismatch_near l hp r.1 p)] with i a' b' m s hs
  have s₁ := hs.2.le.trans (ht.2.trans (min_le_left ..))
  have s₂ := hs.2.le.trans (ht.2.trans (min_le_right ..))
  have u := a' s ⟨hs.1.le,s₂.trans (half_le_self d.1.le)⟩
    (s+ε) ⟨add_pos hs.1 r.1,(add_le_add s₂ r.2).trans_eq (add_halves _)⟩
  have w := b' s ⟨hs.1.le,s₁⟩
  exact ⟨u.1,w.1,m _ hs.1.le,u.2,w.2⟩

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
