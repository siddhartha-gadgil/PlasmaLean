/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularConfiningCore
public import PlasmaLean.Design.CircularFlatten

/-! # Boundary charts and tangency for a confining core -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData

open Set Filter Topology Fields Forms Contract

theorem component_frontier {S : Set Space} (cl : IsClosed S) (a : Space) :
    frontier (pathComponentIn Sᶜ a) ⊆ S := by
  rw [(cl.isOpen_compl.pathComponentIn a).frontier_eq]
  intro y hy
  by_contra hn
  obtain ⟨x,hx,ax⟩ := mem_closure_iff.mp hy.1 _ (cl.isOpen_compl.pathComponentIn y)
    (mem_pathComponentIn_self hn)
  exact hy.2 (JoinedIn.trans ax (JoinedIn.symm hx))

variable {R z : ℝ → ℝ → ℝ} {B : Space → Space}

theorem core_charts {a ε : ℝ} (coredata : ConfiningCore B R z a ε) (emb : EmbeddedTorus R z) :
    let S := range (torusMap R z)
    let U := core R z
    IsPreconnected S ∧ IsOpen U ∧ U.Nonempty ∧ IsCompact (closure U) ∧
      (∀ x ∈ U, x ∉ S) ∧ frontier U ⊆ S ∧
      ∀ x ∈ S, ∃ e : OpenPartialHomeomorph Space ((ℝ × ℝ) × ℝ), x ∈ e.source ∧
        (∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) ∧
        ContDiffAt ℝ 2 e x ∧ ContDiffAt ℝ 2 e.symm (e x) :=
  ⟨isPreconnected_range emb.periodicTorus.continuous_torusMap,
    coredata.op,coredata.connected.nonempty,coredata.compact,
    fun _ h => pathComponentIn_subset h,
    component_frontier emb.periodicTorus.isCompact_range_torusMap.isClosed _,
    fun _ hx => emb.flatten hx⟩

/-- The nonzero angular velocity and the immersion exclude a vanishing
field or clock factor. Every defining function is constant along the path. -/
theorem torus_tangent {ι : ℝ} {r : Space → ℝ} (emb : EmbeddedTorus R z)
    (ft : FieldTorus B R z ι) (zero : ∀ x ∈ range (torusMap R z), r x = 0)
    (diff : ∀ x, r x = 0 → DifferentiableAt ℝ r x) :
    ∀ x ∈ range (torusMap R z), B x ≠ 0 ∧ fderiv ℝ r x (B x) = 0 := by
  rintro _ ⟨⟨θ,φ⟩,rfl⟩
  let p := fun t : ℝ => (θ + t*ι,φ+t)
  let F := torusMap R z
  have p0 : p 0 = (θ,φ) := by simp [p]
  have dp : HasDerivAt p (ι,1) 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).mul_const ι).const_add θ).prodMk
      ((hasDerivAt_id' (0:ℝ)).const_add φ)
  obtain ⟨c,hc⟩ := ft.flow θ φ
  change HasDerivAt (F ∘ p) (c • B (F (θ,φ))) 0 at hc
  have d := ((emb.toPeriodicC2Torus.contDiff_torusMap.differentiable
    (by norm_num)) (p 0)).hasFDerivAt.comp_hasDerivAt 0 dp
  have ne : c • B (F (θ,φ)) ≠ 0 := by
    intro he
    have e := emb.immersion (p 0) ((d.unique hc).trans (he.trans (map_zero _).symm))
    have : (1:ℝ) = 0 := congrArg Prod.snd e
    exact one_ne_zero this
  refine ⟨fun e => ne (by rw [show B (F (θ,φ)) = 0 from e,smul_zero]),?_⟩
  have cn : c ≠ 0 := fun e => ne (by rw [e,zero_smul])
  have dc := (diff (F (p 0)) (zero _ (mem_range_self _))).hasFDerivAt.comp_hasDerivAt 0 hc
  have er : r ∘ (F ∘ p) = fun _ => 0 := funext fun t => zero _ ⟨p t,rfl⟩
  rw [er,p0,map_smul] at dc
  exact (smul_eq_zero.mp (dc.unique (hasDerivAt_const _ _))).resolve_left cn

end PlasmaLean.Circular.Construction.Flow.PhaseData
