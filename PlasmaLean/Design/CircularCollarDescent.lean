/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyConstruction


/-! # Descent of periodic local trace identities to the embedded torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Cauchy

open Filter Topology Fields Forms Real Set

theorem descent {R z : ℝ → ℝ → ℝ} (emb : EmbeddedTorus R z) (inj : InjectiveModPeriods R z)
    {X : Plane → Space} (xa : ∀ a u, X (a+2*π,u) = X (a,u))
    (xu : ∀ a u, X (a,u+2*π) = X (a,u)) {B : Space → Space} {x : Plane}
    (eq : ∀ᶠ y in 𝓝 x, B (torusMap R z y) = X y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y, torusMap R z y ∈ Metric.ball (torusMap R z x) r →
      B (torusMap R z y) = X y := by
  let S := {y : Plane | B (torusMap R z y) = X y}
  have op : torusProj '' S ∈ 𝓝 (torusProj x) :=
    isOpenQuotientMap_torusProj.isOpenMap.image_mem_nhds eq
  have ind := (emb.periodicTorus.isClosedEmbedding_torusEmb inj).isInducing
  rw [ind.nhds_eq_comap,emb.periodicTorus.torusEmb_proj] at op
  obtain ⟨U,hu,sub⟩ := Filter.mem_comap.mp op
  obtain ⟨r,pr,ball⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨r,pr,fun y hy => ?_⟩
  have mem : torusProj y ∈ torusEmb R z ⁻¹' U := by
    rw [mem_preimage,emb.periodicTorus.torusEmb_proj]
    exact ball hy
  obtain ⟨w,hw,ew⟩ := sub mem
  have e : torusMap R z w = torusMap R z y := by
    rw [← emb.periodicTorus.torusEmb_proj,← emb.periodicTorus.torusEmb_proj,ew]
  obtain ⟨m,n,mn⟩ := inj w y e
  have per : X y = X w := by
    rw [mn]
    exact periodic_add_int (fun p => by rcases p with ⟨a,u⟩; simpa using xa a u)
      (fun p => by rcases p with ⟨a,u⟩; simpa using xu a u) w m n
  rw [← e,per]
  exact hw

end PlasmaLean.Circular.Construction.Flow.Cauchy
